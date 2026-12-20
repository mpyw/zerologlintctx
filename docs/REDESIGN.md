# Redesign: a forward abstract interpretation

This document is the design for #454. It is a plan, not a description of
the code: [Architecture](./ARCHITECTURE.md) describes the analyzer as it
is, and stays true until the new analysis replaces the old one. When a
step below lands, this document loses the part that landed, and
Architecture gains it.

## Why

The analyzer answers each terminator by tracing its receiver backwards
(`internal/chain/tracing.go`), and, when the chain has no context, by
walking backwards from the terminator to find a `Ctx` call in place on
the same event (`internal/chain/event.go`, 2,373 lines). What a read
from memory can see is a third backward walk (`internal/ssaflow`).
Each walk carries guards, and each review of a guard finds a
neighbouring hole of the same shape: #439, #449 and #452 each closed
one, and the open issues are the next ones.

The holes are not eight bugs. They are three facts the walks do not
keep:

- **Which event object a value holds.** #448 (another variable holds
  the same event), #453 (a field written through another pointer that
  may be equal), #438 and #431 (a fresh `Ctx` call on a Phi that takes
  the receiver as an edge, or is one edge of it), #442 (a nil or
  `Discard` edge of a Phi).
- **The condition on a path.** #447 (a `Ctx` call in place under a nil
  check), #446 (a fresh `Ctx` call that cannot reach the terminator).
- **What a func literal does with its parameter**, past returning it
  or a chain on it. #441 (recursive, nested, returning a Phi of its
  parameter, or returning it through a struct).

The Lean model of #404 mirrors the guards of the walks, so the model
and the Go code can make the same mistake. That is why the oracle
(#450) gets ground truth from real runs. Proving more guards keeps
that shape: the proof says the walk is right where the model has it,
and the next shape is outside the model again.

So: remodel the analysis so the three facts are explicit, prove the
remodel against the concrete semantics, and rebuild the analyzer on
it. The check does not change. A terminator is reported unless every
run that logs it logs an event with the context, or a nil or disabled
event, which logs nothing.

## The domain

The analysis is a forward abstract interpretation over the SSA control
flow graph of a function, with summaries for the func literals and
declared functions of the package. At each program point it keeps an
abstract state with three parts: what each SSA value may hold, what
each abstract cell may hold, and the context state of each abstract
object.

### Abstract objects

An abstract object stands for the concrete objects one allocation
site makes, over every run and every iteration of a loop:

| Site | Object |
|------|--------|
| A call that makes an Event (`Logger.Info`, `Event.CreateDict`, …) | An event object |
| A call that makes a Logger or a Context (`Logger.With`, `Context.Logger`, `zerolog.Ctx`, `Logger.Output`, …) | A logger object |
| `ssa.Alloc`, `ssa.MakeSlice`, `ssa.MakeMap`, `ssa.MakeChan`, a composite literal | A cell object, with a cell per field or element |
| A parameter, a global, a value a call the analysis cannot see returns | An unknown object of its type, one per type |

Which call makes what is `zerologapi.Classify`, as now: the API table
ported from zerolog's source does not change. A chain method of Event
returns its receiver, so it makes nothing and its result holds the
objects its receiver holds. A method of Logger or Context returns a
copy, so it makes a logger object whose context state is derived from
its receiver's (below).

Two choices in that table carry the soundness of the whole design:

- **One unknown object per type.** Two pointer parameters of the same
  type may be equal, so `p` and `q` in #453 hold the same abstract
  object, and a store through `q.e` is a store to the cell a read of
  `p.e` sees. The price is false positives where two parameters of a
  type are in fact distinct and only one is written. The corpus
  measures that price; splitting unknown objects by parameter, with a
  may-alias relation between them, is the refinement if it is too
  high, and it changes no other part of the design.
- **A site in a loop is one object.** The event of the latest
  iteration and the event kept from an earlier one are the same
  abstract object, so its context state is the join of both. That is
  the summary every allocation-site analysis makes, and it is what
  the "Events made in a loop" and "Fresh contexts on another run"
  limitations are about. A recency refinement (the latest iteration
  apart from the earlier ones) is possible later; it is not in the
  first domain.

### Abstract values and cells

An abstract value is a set of tokens:

| Token | Meaning |
|-------|---------|
| `nil` | The nil event, or a nil pointer |
| An abstract object | That object, or one of the objects its site made |
| `unknown` | A value the analysis cannot see: the caller's event, what a channel of unknown origin holds, what an unseen call returns |

Each SSA value holds an abstract value. SSA values do not change, so
a Phi holds the join of its edges, and a value is computed once its
operands are. The fixpoint is over blocks and cells, not over SSA
values, except where a loop carries a value around.

A cell is a place that holds an abstract value and can be written:
a field or element of an abstract object, a local variable that SSA
keeps in memory (`ssa.Alloc`), a captured variable, a global. A cell
of an unknown object is a cell like any other, so a field of a
caller's struct is tracked, as one summary cell for every caller
struct of that type.

A store is a **weak update**: the cell holds the join of what it held
and what is stored. A store through a value that may hold several
objects writes the cell of each. Weak updates are what make the
transfer functions monotone, and they are the reason #453 is caught:
`q.e = l.Info()` joins the plain event into the one cell, and
`p.e.Msg("")` then sees an object that may have no context.

A **strong update** (the cell holds only what is stored) is allowed
only where the cell is known to be one concrete cell and the store
runs on every path that reaches the read after it: a local variable
that has not escaped, written in the function that made it. That is
the common case (`e = l.Info(); e = e.Ctx(ctx); e.Msg("")` through a
variable SSA keeps in memory), and without it every reassignment
would join the old value in and report. The condition is stated once,
as a predicate on cells, and the Lean proof takes it as a hypothesis
with a counterexample for each way it can fail, as the guards have
now. Everywhere else, weak.

### Context state

Each abstract event or logger object has a context state: the set of
provenances it may have at this point. A provenance is where the
context of the concrete object came from:

| Provenance | Set by |
|------------|--------|
| `none` | Made from a Logger with no context, and no `Ctx` call since |
| `event` | `Event.Ctx(ctx)` with a context that is not fresh |
| `context` | `Context.Ctx(ctx)`, carried into the Logger and its events |
| `stored` | `zerolog.Ctx(ctx)` or `log.Ctx(ctx)`: the Logger stored in the context |
| `fresh` | A `Ctx` call given `context.Background()` or `context.TODO()` |
| `disabled` | `Event.Discard` ran on it; it logs nothing |
| `unknown` | The caller's object, or one an unseen call may have changed |

These are the `Sources` of `zerologapi`, plus `none`, `fresh`,
`disabled` and `unknown`. A state is a subset, read as "may be any of
these". An object **must have context** when its state is a non-empty
subset of `{event, context, stored}`. It may log without context
when `none`, `fresh` or `unknown` is in the set. `disabled` alone
logs nothing; joined with another provenance it means some runs log
and some do not, and the ones that log are judged by the other
provenance.

The transfer rules are the API table, read forwards:

- A handoff (`Logger.Info`) makes an event object whose state is the
  state of the Logger it is made from.
- `Event.Ctx(ctx)` writes the state of every object its receiver may
  hold: joined with `{event}`, or with `{fresh}` when the argument
  may be fresh, or replaced where the update is strong. It returns
  its receiver, so the result holds the same objects. This is the
  in-place call, with no separate walk: `q.Ctx(ctx)` in #448 writes
  the object `p` also holds, because `p` and `q` hold the same token.
- `Context.Ctx(ctx)` makes a logger object in state `{context}`,
  joined with what the Context it is called on already had.
- `Logger.Output(w)` makes a logger object whose state keeps
  `stored` and drops `context`, as `Keeps` says now. In general a
  chain or handoff call keeps the provenances its `Keeps` names and
  turns the rest into `none`.
- `Event.Discard` joins `disabled` into its receiver's objects and
  returns `nil`.
- A terminator changes nothing. zerolog resets a sent event and
  pools it; the analyzer has always read a sent event as keeping its
  context, and the oracle disables the pool to match. The redesign
  keeps that reading, as a stated hypothesis of the semantics, not
  as a fact about zerolog.

Whether a context argument is fresh is itself an abstract value: a
context value is `fresh`, `other`, or both. `context.Background()`
and `context.TODO()` are `fresh`; a parameter, a global and a call
the analysis cannot see are `other`; a Phi, a load and a conversion
join. That replaces `isFreshContext` and its resolver with the same
fixpoint that tracks everything else, and the cases it cannot see
(a global, a store by a closure) become joins with `other`, which is
the safe direction for a fresh claim: a call is taken to replace the
context only when the argument must be fresh.

### Join, loops, and termination

The join of two states is pointwise union: of the tokens each value
and cell may hold, and of the provenances of each object. The domain
is finite — finitely many sites, cells, tokens and provenances — and
every transfer function is monotone under weak updates, so the least
fixpoint is reached by iterating to stability. **No widening is
needed**, and no guard decides when to stop. A loop is not a special
case: the state at the header is the join of the entry edge and the
back edge, iterated.

Strong updates are the one non-monotone part. They are confined to
cells that have not escaped and are written only in their function,
where the value after the store does not depend on the value before
it, so iterating still terminates: the cell takes the stored value,
and the stored value only grows. The proof obligation is exactly
that sentence.

### Path conditions

A forward state at a block is the join over the paths that reach it,
so a condition on a path is kept only where an edge refines the
state. The first domain refines two things:

- **Nil checks.** On the edge where `e != nil` holds, `nil` is
  removed from what `e` may hold; on the edge where `e == nil`
  holds, `e` holds only `nil`. That is #447: under the check, the
  receiver of `e.Ctx(ctx)` is the one event, never nil, so the call
  writes it, and `o.Msg` after it is silent. It also covers
  `if e == nil { return }`.
- **Branches on constants**, as `LiveFlow` does now: an edge no run
  takes carries no state. `for range 1` and its kin stay folded.

#446 needs no refinement: a fresh `Ctx` call in a branch that
returns, or after the terminator, never flows into the state at the
terminator, because the state only flows forwards along edges that
reach it.

Related conditions (#430: `if !c` against `if c`, `i == 0` against
`i == 1`) are not kept. Keeping them means a disjunctive domain —
several states per block, split by the conditions taken — which
multiplies the state and the proof. It stays a limitation, with its
fixture, until the corpus or the oracle says it costs reports that
matter. The same goes for a loop counter of one run (#391):
`for i := 0; i < 1; i++` is a Phi the domain does not fold.

### Closures and func literals

A func literal is analyzed once, as a function whose parameters and
captured variables hold abstract values, and whose effects are a
summary: what it returns, what it writes to the cells and objects it
can reach, and the terminators it checks. The entry state of a
function is the join of the states at its calls, so a summary is
context-insensitive unless it is cloned per call site (an open
choice below); applying it at a call joins its writes into the state
there and gives its return value. Recursion, a literal that calls
another, one that returns a Phi of its parameter or a struct holding
it (#441) are then ordinary: the summary is a fixpoint over the call
graph of the package, and a return value is an abstract value like
any other.

How a closure runs decides how its summary is applied:

| Form | Applied |
|------|---------|
| Called where it is made, or through a variable | At each call, with the state there; its writes flow back |
| Deferred | At each return after the `defer`, with the state there, joined; and at each point after the `defer` where a call may panic, if panics are modeled (below) |
| Started with `go`, stored, passed on | As interference: from where it is made to the end of the function, the cells it writes and the objects it may change hold the join of the state and its writes, and its terminators are checked against that joined state |
| Both called and deferred | Both of the above, each at its own points |

The last row is the "A closure both called and deferred" limitation,
gone: nothing reads it as escaping unless it escapes. Stores by a
closure are seen, because its writes are part of its summary, which
closes that limitation in both directions. A deferred closure that
captures a variable declared in a loop captures the cell of that
iteration; cells are per allocation site, so the summary reads the
joined cell, which is sound and may report where the current
analyzer, reading it as escaping, also reports. Nested closures are
summaries of summaries, by the same fixpoint.

Declared functions of the package get summaries the same way, which
is what "Helper function returns" and "Events logged in another
function" wait for. A function of another package, a method through
an interface, and a function value the analysis cannot resolve are
unseen calls, below.

### Calls the analysis cannot see

An unseen call may do anything to what it can reach: the objects and
cells passed to it, and through them, transitively. The sound
reading is to havoc them: their context state joins `unknown`, and a
cell it may write joins `unknown`. It may also keep what it was
given and use it later, so an object passed to an unseen call is
escaped from then on, and a later write to it is a weak update.

That is the choice with the largest precision cost, and it reverses
two current limitations: "Writes through another reference" (#115,
a false negative today) and "Stores by a function" (its false
positive mirror) both become "the call may have written anything",
which reports where the current analyzer is silent in the first case
and stays silent in the second only when the state before the call
already must have context. Whether that trade is worth it is a
measurement, on the corpus and the oracle, not a matter of taste:
the design takes the sound reading first, and a refinement (havoc
only what the call can reach by type, or only cells whose address
was given) is admitted only with the measurement that asks for it
and the proof obligation it creates.

A channel, a map and a slice are cells of their allocation site, so
a send and a receive, a map store and lookup, and a slice literal
and an index meet in the one summary cell. `sync.Pool` is a cell
whose `New` function is a summary applied once; `Get` reads the
cell. An event received from a channel of unknown origin holds
`unknown`.

### The verdict at a terminator

A terminator is silent when every token its receiver may hold is
`nil`, or an object that must have context, or an object whose state
is `disabled` alone. Otherwise it is reported. Direct logging is
the same on the Logger. That is the whole verdict: no merge algebra,
no neutral, no memo of traces in progress. A value that may hold
`unknown` is reported, as a value with no source is now.

The directive handling, the message, and which functions have a
context in scope do not change.

## What the domain keeps, issue by issue

| Issue | Fact the domain keeps | Result |
|-------|----------------------|--------|
| #431, #438 | A Phi holds a set of object tokens; a fresh `Ctx` call weak-updates every object its receiver may hold, whichever Phi the receiver came through | Closed. The fresh provenance joins the state of the shared object, and the terminator on the other Phi sees it |
| #441 | A func literal is a summary over abstract values, in a fixpoint over the call graph; a return is an abstract value, through a Phi or a struct cell | Closed for literals of the package, recursive and nested included. A context-insensitive summary joins the arguments of every call, so a literal called with a plain event in one place and a contextual one in another may report at the second; that is a precision cost to measure, not a hole |
| #442 | `nil` is a token, and `Discard` joins `disabled` into the receiver's objects and returns `nil` | Closed. A Phi of an event and nil, or of an event and a `Discard` result, holds both facts at once, and a `Ctx` call on it updates the event and not the nil |
| #446 | State flows forwards along edges that reach a point | Closed. A fresh call that cannot reach the terminator never enters its state |
| #447 | Nil refinement on the edges of a nil check | Closed |
| #448 | Two variables can hold the same object token; `Ctx` writes the object, not the variable | Closed |
| #453 | One unknown object per type, so two pointer parameters may alias; a store through one is a weak update of the cell the other reads | Closed, at the price of false positives where same-type parameters are distinct. See the unknown-object choice above |

## What the domain keeps, limitation by limitation

The list is [Known Limitations](./ARCHITECTURE.md#known-limitations).
"Closed" means the shape is decided by the domain, in the sound
direction; where that direction is "report", the false positive it
may cost is named. "Kept" means the domain does not keep the fact,
and the limitation and its fixture stay, with the reason.

### False positives

| Limitation | Outcome | Why |
|------------|---------|-----|
| Helper function returns | Closed in the package, kept outside it | A declared function of the package has a summary. A function of another package is an unseen call and returns `unknown` |
| Channels | Closed for a channel the analysis sees made, kept otherwise | A channel is a summary cell of its site; a channel of unknown origin holds `unknown` |
| `sync.Pool` | Closed where `New` is seen, kept otherwise | The pool is a cell, `New` a summary applied once, `Get` a read |
| Slice literals and map elements | Closed, with joins | An element or a map value is one summary cell per site, so every element and every key joins. A literal of one contextual event is silent; a map that also holds a plain one reports |
| Elements at an index computed in a loop | Kept | The element cell is a summary over iterations, and a store at a computed index is a weak update, so an earlier iteration's plain event stays joined. A constant index gets its own cell; a computed one does not. Recency or index refinement is a later domain |
| A closure both called and deferred | Closed | Each form is applied at its own points |
| Stores by a closure | Closed | A closure's writes are its summary, applied at calls, at returns, or as interference |
| Stores by a function (#115) | Closed in the package, kept outside it | A summary sees the store. An unseen call havocs the cell, which still reports the `setCtx` shape: the analysis cannot tell a store of a contextual Logger from any other write |
| In-place `Ctx` through another reference (#139) | Closed | `Ctx` writes the object; a terminator in a closure reads the same object's state |
| Pointers picked on many branches | Closed | A points-to set has no cap. The cost is state size, measured on the corpus, not a cutoff in the semantics |
| A method value assigned twice, in a closure | Closed | A function value is a token (a literal and its bindings, or a bound method and its receiver); a cell holds a set of them and a call applies each summary and joins |
| A pointer read in a closure that is not only called | Closed, with joins | Captured cells are shared, and a deferred or escaping closure reads the joined state at its points. The join may hold a store no single run sees, which can report |
| A Phi in a field that may hold another pointer | Closed | The field cell holds a set of pointer tokens; a store through the Phi weak-updates each target's cell |
| A pointer made again in a loop, with a `defer` | Kept in part | The deferred summary is applied at the returns, but the pointer's site is one object over iterations, so the pointee of an earlier iteration stays joined. Recency is the missing fact, as above |
| A struct loaded through a pointer a call returns | Closed, with joins | The returned pointer holds the unknown object of its type, whose field cell every read shares, so two reads are the same event. Every caller struct of the type shares it too, which can report |
| `Context.CreateDict` | Closed | The transfer uses `Recv`, `Result` and `Keeps` for every kind, so a dict event is made in the state of its Context. `Classify` keeps the exception row; only the kind stops mattering |
| An IIFE with an unreachable return | Closed | A terminator is checked in the state that reaches it; an unreachable return has the bottom state and reports nothing |
| A pointer put in a field, with a call after it (#390) | Closed, unless the call is unseen | Points-to and cells need no quiet interval. An unseen call between the store and the read havocs what it can reach, which can report again |
| A loop with a counter of one run (#391) | Kept | The domain has no numbers. Folding `i < 1` needs a numeric fact about a Phi, which no other case asks for |
| A fresh `Ctx` call that cannot reach the terminator (#446) | Closed | Forward flow, above |
| A nil check on the receiver of `Ctx` (#447) | Closed | Nil refinement, above |
| Related branch conditions (#430) | Kept | The state at a block is one join, not a set of path conditions. A disjunctive domain is a later step, taken only if measurement asks for it |

### False negatives

| Limitation | Outcome | Why |
|------------|---------|-----|
| Events logged in another function | Closed in the package, kept outside it | A summary checks the terminators of the callee in the state its arguments give it. An unseen callee that logs its argument is not checked; passing an event to one escapes it, and havoc joins `unknown` into its state, so a later terminator on it reports |
| A Logger used as `io.Writer` | Kept | `fmt.Fprint(l, "x")` is an unseen call, and the domain does not know it logs. Closing it is a catalog of writer sinks, not a fact about state; it can be added as one, with the same status as the `Logger.Write` exception |
| An event used through an interface | Closed where the value is seen, kept where it is not | An interface value holds tokens like any other, and an invoke on a value that may hold an event object is checked as the terminator it names. An interface parameter holds `unknown` and is not checked, as a parameter of Event type is not |
| Events made in a loop | Closed, by reporting | One object per site joins the runs, so a `Ctx` call that counts for the latest run only leaves `none` in the joined state and the terminator reports. The miss becomes a possible false positive on the shapes that were in fact safe |
| Events stored back | Closed, by reporting | A `Ctx` call on a read that may hold several events weak-updates each; the provenances it does not remove stay, and a nil token stays |
| The caller's event copied over | Closed, by reporting | The cell is weak-updated with the other caller value, whose token is `unknown`, and the later read joins it |
| Panics | Closed if panic points are modeled, kept if not | A deferred summary can be applied at every point after the `defer` where a call may panic, as well as at the returns. That reports the marshaler shape, which is a true report, and also shapes where the call cannot in fact panic. The choice is measured, below |
| Writes through another reference (#115) | Closed, by reporting | May-alias unknown objects and havoc at unseen calls make the write visible as a join with `unknown` |
| Fresh contexts in a func literal | Closed | The literal's summary carries the fresh write to its call |
| Fresh in-place `Ctx` through another reference | Closed | The object state is shared with the closure that captures it |
| Fresh contexts on another run | Closed, by reporting | The site summary joins the runs, so `fresh` stays in the state of the object a later iteration reads |
| A pointer in a field | Closed | A context value behind a pointer is an abstract value in a cell, wherever the pointer was read from |
| An address given more than once | Closed | The cell holds the context value; each summary that receives its address reads and writes the same cell |
| Stores by a closure | Closed | As the false positive row |

The pattern in the second table is the point of the redesign. Most
false negatives close by reporting, because a joined state that may
have no context is reported. The current analyzer is silent in
those shapes because a walk that does not see a write takes the
value before it. The new analysis will report more, in exactly the
shapes where it cannot prove the context, and the corpus diff is
where that cost is read before it ships.

## The Lean statement

The proof is about the domain, not about a walk. It needs three
things, in this order:

1. **A concrete semantics that can alias.** `Prog` and its runs are
   the starting point, and the library model (`Zerolog.lean`, the
   catalog ported from zerolog's source) does not change. What the
   semantics does not have yet is exactly what the domain keeps:
   two pointer parameters that may be equal (today each root has its
   own cells), a call that writes memory it was given (#115), a
   closure that writes what it captures, a nested closure, and a
   deferred closure that captures a variable declared in a loop.
   Those are extensions of `Prog`, each with the run that shows why
   it is needed, in the style of the `*_needed` theorems. The ghost
   of the in-place fragment — which event each value is, and the
   state of each event — is promoted into the main semantics, so
   event identity and `Ctx` in place are one mechanism, not an
   overlay on a snapshot semantics. `Place.cover` and its lemmas
   are kept: they are what strong and weak updates ask.
2. **The abstract semantics as a function.** The domain above, as
   Lean definitions: abstract objects, tokens, cells, provenance
   sets, the transfer of each instruction form, the join, and the
   least fixpoint. No guards: a case the domain does not keep is a
   transfer that joins `unknown`, stated once.
3. **Soundness, as one theorem.** In words:

   > For every program, every run of it, and every terminator the
   > run reaches: if the abstract state at that terminator is
   > silent — every token its receiver may hold is `nil`, `disabled`
   > alone, or an object whose provenance set is within
   > `{event, context, stored}` — then the event the run logs is
   > nil, disabled, or carries the context.

   The proof is the standard one: a concretization relation between
   a run state and an abstract state, preserved by each transfer
   (local soundness), by the join, and by the fixpoint (Park
   induction). The hypotheses are named once: the SSA shape, as in
   #404; a sent event keeping its context, as the oracle assumes;
   and, if panic points are not modeled, that a deferred call runs
   at a return. Each hypothesis keeps its counterexample theorem,
   so what it costs stays stated.

What is discarded is the guard-mirroring layer: `Tracer.lean`,
`Guards.lean`, `InPlace*.lean` and `Chain.lean` as statements about
walks, and `Verdict.lean` and `Cycle.lean` with the verdict algebra
they prove. What is kept is the concrete semantics, the library
model, the exporter and generator machinery that holds Go to Lean,
and the oracle, which stays the ground truth that neither model
supplies.

The Go code is held to the abstract semantics the way it is held to
the model now: generated programs are exported, the Lean abstract
semantics and the Go analysis both run on them, and their verdicts
at each terminator must agree, with a floor for each shape so a
generator cannot go vacuous. `scripts/controls.sh` seeds a bug in
each transfer rule — a store that does not weak-update, a `Ctx` call
that writes one object instead of every object its receiver may
hold, a join that drops a provenance — and requires a check to
catch it.

## The Go implementation

A new package, `internal/abstract`, beside the old ones, importing
`zerologapi` and nothing of `chain` or `ssaflow`:

| Part | What it does |
|------|--------------|
| `domain.go` | Tokens, cells, provenance sets, the state, the join |
| `transfer.go` | One instruction form at a time, by `zerologapi.Classify` for zerolog calls |
| `fixpoint.go` | The worklist over blocks, and over the call graph for summaries |
| `summary.go` | A function summary: return value, writes, terminators, as a function of the entry state |
| `check.go` | The verdict at a terminator and at a direct log call |

`internal/directive` and the context-in-scope logic of
`internal/chain/context.go` are reused as they are, as are
`ssaflow`'s place geometry, live-edge pruning and callee resolution
where the transfer functions need them. What is replaced is about
6,000 lines: `internal/ssaflow/store.go` and `match.go`, and
`internal/chain/event.go`, `tracing.go`, `verdict.go` and `memo.go`.
The new core should be smaller than what it replaces; if it is not,
that is a sign the domain has grown a guard. The checker
keeps its shape: every call, `go` and `defer` statement is a point
where a summary is applied or a verdict is read.

Performance is a design constraint, not an afterthought. The state
is per function, the sites are the calls of the function, and the
fixpoint is monotone over a finite domain, so the work is bounded
by blocks times state height. The shapes that took the walks
quadratic time (#247) are the first benchmark, and the corpus run
time is the second. A points-to set with no cap is the risk; if a
function makes the state explode, the answer is a coarser cell for
that function, stated as a limitation, not a silent cutoff.

### Prototype decisions (step 3)

The Go prototype behind `-abstract` takes the first option of each
open choice below, so the measurements of step 4 are of one stated
domain: one unknown object per type, full havoc of what an unseen
call can reach, context-insensitive summaries, and deferred calls
applied at returns only (panic points are not modeled, so the
Panics limitation is kept). The remaining choices are pinned as
follows, because the transfer functions cannot be written without
them:

- **Strong updates.** A store replaces a cell only where the target
  is one exact cell: a single non-unknown, non-global object token,
  a field or constant-index path (not a summary element, map or
  channel cell), and, for a site in a loop, no other live reference
  to that object in the state, so an instance kept from an earlier
  iteration is not erased. Everywhere else the store is weak. An
  `Event.Ctx` call replaces the provenance of its receiver's object
  under the same shape: the receiver holds exactly that one object
  (no `nil`, no `unknown`), the object is not one a goroutine or an
  escaping closure may write concurrently, and a loop site has no
  other live reference. Otherwise the provenance is joined. Making
  an event, Logger or Context at a site likewise replaces the
  site object's provenance only when no earlier instance is kept
  live; otherwise it joins. This is the predicate the proof takes
  as a hypothesis; #447 and #448 are the shapes it is for, and a
  `Ctx` call on a Phi of an event and `nil` stays a join, so the
  S67 shape of #442 (the `nil` is a `Discard` of the same event)
  still reports: the domain keeps no correlation between the `nil`
  token and the `disabled` provenance, and closing that shape
  needs one. The second shape of #448 is the same gap: a chain
  taken from a Phi before a join holds the same token set as the
  Phi, and a `Ctx` call on it is a weak update of every object in
  the set, so the terminator on the Phi still reports. Both are
  correlations between two values holding the same choice, which
  a token set per value does not keep.
- **Fresh arguments.** A `Ctx` call is fresh only when its argument
  must be fresh, as above. An argument that may be fresh and may
  be the context in scope gives the source provenance, not a join
  with `fresh`.
- **Entry states.** A declared function is seeded with unknown
  parameters, as a caller outside the package may call it and an
  uncalled function is still checked. A func literal or a wrapper
  is seeded only by its calls, and by an unknown entry when it
  escapes (stored, returned, passed to an unseen call, or started
  with `go`). A summary is applied by joining its may-writes, and
  replacing the cells and provenances it writes on every path to a
  return with its exit values, which are themselves joins over
  every call.
- **Verdict points.** A deferred terminator is judged in the state
  at the returns after its `defer`; a terminator started with `go`
  is judged in the join of the `go` point and the returns, since
  the goroutine may run at either. A closure that escapes is
  judged in the join of its creation point and the returns of the
  function that makes it, with unknown parameters.

## Migration

The current analyzer keeps shipping until the new one earns the
swap. Each step is a pull request that leaves the tree green:

1. **This document**, and the issue map in it. No code.
2. **The domain in Lean, as definitions and the soundness
   statement**, with the concrete semantics extended to alias.
   No proof yet, and no Go change. This pins the semantics the
   prototype is measured against.
3. **A Go prototype in `internal/abstract`**, behind a flag the
   analyzer does not set by default. It runs on the fixtures and
   the corpus in shadow: its diagnostics are diffed against the
   current analyzer's, and every difference is classified as an
   issue above closing, a limitation changing, or a bug in the
   prototype. The oracle runs against it, and its miss and
   false-report rates are read against the current rates.
4. **The measurements that decide the open choices**: havoc at
   unseen calls, one unknown object per type, panic points for
   deferred calls, context-insensitive summaries. Each is a corpus
   diff and an oracle rate, taken before the choice hardens.
5. **The proof**, transfer by transfer, with the differential test
   holding Go to the Lean abstract semantics and controls seeded
   in each rule.
6. **The swap.** The flag becomes the default, the fixtures'
   `// LIMITATION` comments and the Architecture limitation list
   are rewritten to the kept rows above, and `internal/chain`'s
   tracer and in-place walk and `internal/ssaflow` are deleted.
   The corpus golden files change only where a difference was
   classified in step 3.
7. **#404 closes** when its remaining step 4 cases are either in
   the new semantics or named as limitations here, and the finite
   parts of `proof/` are moved to Go tests as its comment asks.

## Order: prototype first, statement first

The recommendation is a **Go prototype first, with the Lean domain
and soundness statement written before it** — step 2 before step 3,
the proof in step 5.

The reason is that the open choices are precision choices, and
precision is measurable only in Go, on the corpus and the oracle.
Havoc at unseen calls and one unknown object per type could each
report on real code at a rate that makes the analyzer unusable, and
a proof of a domain that reports too much is a proof of the wrong
domain. The current analyzer's value is that it is quiet on real
modules; the corpus is five of them, pinned, and the oracle gives
miss and false-report rates per shape. Those two measurements,
taken on a prototype, decide the domain. The proof then proves the
domain that survived measurement.

The statement still comes first, for the opposite reason: without
it, a prototype drifts into a new set of guards, each added because
a fixture asked for it, and the redesign repeats the pattern it
exists to stop. The Lean definitions of the domain and the
soundness statement are the contract the prototype is written
against; a transfer rule that is not in the definitions does not go
into the prototype. What waits is only the proof, which is the
expensive part and the part that measurement can invalidate.

## Open choices

These are decided by the measurements in step 4, or by the owner,
not by this document:

- **Havoc at unseen calls**: full havoc of what a call can reach,
  or havoc only of cells whose address was given, or only of
  objects of zerolog type. Each step down is a soundness hypothesis
  with a counterexample.
- **Unknown objects**: one per type, or one per parameter with a
  may-alias relation. The second is more precise and more state.
- **Panic points**: check deferred calls where a panic could run
  them, or only at returns, keeping the Panics limitation.
- **Summaries**: context-insensitive, or cloned per call site for
  func literals only. Cloning is precision bought with state.
- **Strong updates**: the predicate on cells that may be strongly
  updated, and whether an object state may ever be replaced rather
  than joined (a `Ctx` call on a receiver that must hold one
  non-escaped object).
- **Recency and disjunction**: whether a later domain splits the
  latest loop iteration from earlier ones, or keeps path
  conditions. Both are named here so their absence is a decision,
  not an oversight.
