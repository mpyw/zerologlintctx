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
| A parameter, a global, a value a call the analysis cannot see returns | An unknown object of its origin and type, one per origin (step 4) |

Which call makes what is `zerologapi.Classify`, as now: the API table
ported from zerolog's source does not change. A chain method of Event
returns its receiver, so it makes nothing and its result holds the
objects its receiver holds. A method of Logger or Context returns a
copy, so it makes a logger object whose context state is derived from
its receiver's (below).

Two choices in that table carry the soundness of the whole design:

- **One unknown object per origin, may-aliasing the others of its
  type.** Two pointer parameters of the same type may be equal, so
  `p` and `q` in #453 hold different unknown objects that may
  alias: a store through `q.e` is strong on `q`'s cell and a weak
  write into the cell a read of `p.e` sees. Step 3 took one
  unknown object per type instead, and measured its price in false
  positives where a store through one parameter is read back
  through the same one; step 4 is the refinement, pinned in the
  step-4 decisions below.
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
caller's struct is tracked, as the cell of that parameter's object.

A store through a value that may hold several objects writes the
cell of each. Of its own cell it may be a **strong update** (the
cell holds only what is stored) where the cell is known to be one
concrete cell: a local variable that has not escaped, written in
the function that made it, or a pointer parameter, whose one
instance the store overwrites. That is the common case
(`e = l.Info(); e = e.Ctx(ctx); e.Msg("")` through a variable SSA
keeps in memory, `*b.p = b.p.With().Ctx(ctx).Logger()` read back
through `b.p`), and without it every reassignment would join the
old value in and report. Of every cell it may alias — the same
path in another object of the type, at least one of them unknown —
the store is a **weak update**: the cell holds the join of what it
held and what is stored. Weak updates are what make the transfer
functions monotone, and they are the reason #453 is caught:
`q.e = l.Info()` joins the plain event into the cell `p.e` reads,
and `p.e.Msg("")` then sees an object that may have no context.
The condition for a strong update is stated once, as a predicate
on cells, and the Lean proof takes it as a hypothesis with a
counterexample for each way it can fail, as the guards have now.
Everywhere else, weak. The step-4 decisions pin the predicate.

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
is finite, and the code enforces each part of that: objects are
sites, parameters, globals and unknown origins of the package,
capped past a bound to the generic unknown object of their type
(step 4); a value's field nesting follows the type of the value,
and a recursive type is reached only through a pointer, slice, map
or channel, whose value is a token, not a nested field value, so
the nesting depth is bounded by the type structure of the package;
the functions analyzed are the package's functions and the func
literals and wrappers in them, a finite set the fixpoint discovers
but does not create; the weak writes are capped per type and path
and per state, collapsing into summary writers and keys (step 4);
and a value naming more than a cap of objects collapses to the
unknown token. Every transfer function is monotone under weak
updates, so the least fixpoint is reached by iterating to
stability. **No widening is needed.** The round cap in the code is
a guard against a broken finiteness argument, not part of the
semantics: if it fires, the state is below the fixpoint, so every
terminator of the package is reported rather than judged silent.
The fixture and oracle runs take it as a failure instead
(`ZLC_ABSTRACT_REQUIRE_UNCAPPED`, set by every abstract fixture
run and by the oracle under `-abstract`), so a broken finiteness
argument fails CI rather than passing as a fallback; the corpus
runs must still show it never fires. A loop is not a special case: the state at the header
is the join of the entry edge and the back edge, iterated.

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
  `if e == nil { return }`. An unknown object may be nil although
  its value holds no `nil` token — a parameter error, a pointer a
  call returned — so only a value of known objects alone makes
  the `e == nil` edge unreachable; taking the edge past an error
  check for unreachable silenced most of the corpus diff measured
  in `docs/ABSTRACT_SHADOW.md`.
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
escaped from then on, and a later write to it is a weak update. A
Logger or Context is a value, not a pointer: a copy passed on or
stored in a global carries its provenance with it, and changing
another copy does not change this one, so havoc joins `unknown`
into the provenance of an event, which is a pointer, and of a cell
it may write, not into a Logger or Context copy it merely holds.
What a call can reach is what its arguments reach: a global the
arguments do not name is not reached by every unseen call, or it
would be concurrent from the first call on and no must-write fact
could ever guard it.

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
| #453 | One unknown object per origin, may-aliasing the others of its type, so a store through one parameter weak-writes the cell the other reads | Closed, at the price of false positives where same-type parameters are distinct and one is written. See the step-4 decisions |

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
| A struct loaded through a pointer a call returns | Closed, with joins | The returned pointer holds the unknown object of that call, whose field cell every read of it shares, so two reads are the same event; a store through another pointer of the type weak-writes that cell, which can report |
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
| `domain/` | Tokens, cells, provenance sets, the state, the join, and the object table they are keyed by |
| `transfer_*.go` | One instruction form at a time, by `zerologapi.Classify` for zerolog calls |
| `fixpoint.go` | The worklist over blocks, and over the call graph for summaries |
| `summary.go` | A function summary: return value, writes, terminators, as a function of the entry state |
| `check.go` | The verdict at a terminator and at a direct log call |

The domain is a subpackage because it is the one layer with a
clean boundary: values, states, objects and the table are data
and lattice operations, and nothing in them needs the transfer,
the summaries or the fixpoint — a deferred call in a state is
an interface the transfer implements, cloned and joined but
never read. Its names are therefore plain (`domain.Value`,
`domain.State`, `domain.Prov`); the `domain` prefix every
declaration carried in the flat package was qualify for a
namespace that no longer shares a package. The rest stays
flat, and that is the cycle, not a preference: the engine
holds the summaries and the findings, the transfer applies
summaries and records findings, and a summary is built by
running the transfer, so transfer, summary, fixpoint and
check cannot be layered without an interface per call between
them. declscope's namespaces (`transfer` against the rest)
are what holds that part apart, and qualify is on demand, so
their names keep the prefix only where the package has the
second namespace to tell apart.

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
  needs one. The second shape of #448, a chain taken from a Phi
  before a join, is closed by the must-write facts of step 5:
  the chain and the Phi hold the same token set, and the fact
  guarded by that set is the correlation.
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
  function that makes it, with unknown parameters. A deferred or
  goroutine terminator whose receiver was loaded from an address
  is judged on what that address holds at the judgment point,
  not on the value loaded at registration: the plan keeps the
  address, and the verdict reloads it.

### Step 4 decisions

Step 3 measured the first options (see
[ABSTRACT_SHADOW.md](./ABSTRACT_SHADOW.md)): 273 of the 310 new-only
diagnostics were in `good` fixtures, concentrated in `memory`,
`inplace` and `phi`, and the dominant shape was a store through a
pointer parameter read back through the same pointer, which the one
unknown object per type makes a weak update of a cell whose initial
value is unknown. That is the price the unknown-object choice above
said the corpus would measure, and it is too high. Step 4 takes the
refinement that choice named, as the Lean domain now defines it
(`mayAlias`, `strongStore`, `strongProvObject` in
`proof/ZerologLintCtx/Abstract.lean`): **one unknown object per
unknown origin, with may-alias weak writes**. The rest of this
section pins how the Go domain carries that, where it differs from
the Lean definitions, and the bounds that keep a corpus module
inside memory. A transfer rule that is not here or in the prototype
decisions above does not go into the prototype.

- **Origins.** An unknown object is keyed by its origin and its
  type: a parameter or free variable of a function, the result of
  one unseen call, the value one load of an unknown or global cell
  first materializes, a value asserted or converted to a type its
  token does not have, and one generic unknown object per type for
  a value with no origin the analysis can name (what havoc joins
  into a cell, a zero value with no site). The type is part of the
  identity: two origins of different types never may-alias, and a
  token whose type is not the type of the value it flows into — an
  interface assertion, a conversion between pointer types — is
  replaced by the unknown object of that instruction and the new
  type, so may-alias is only ever between objects of one type. An
  embedded field is a field path of its holder, so its address
  needs no special case. A global is its own object, of unknown
  class for may-alias: a parameter may point at it.
- **May-alias and weak writes.** Two different objects of one type
  may alias when at least one is unknown (a global counts as
  unknown); two allocation sites never do. Every modeled write —
  a store, an in-place `Ctx`, `Event.Discard`,
  `Logger.UpdateContext` with a callback the analysis cannot see,
  the havoc of an unseen call, and the application of a summary —
  weak-writes its may-alias cells and objects: a store through a
  parameter joins what it stores into the same-path cell of every
  same-type object it may alias, a store to a known site joins it
  into the unknown objects of its type, and a provenance write
  joins into the may-alias objects likewise. Making an object
  weak-writes no alias: a new instance is distinct from every
  object that already exists, and an unknown origin that arises
  later and may be it starts from `unknown`. A load reads its own
  cell, joined with the weak writes that reached it; that is what
  makes `*b.p = …; b.p.Info()` silent (the store is strong on its
  own cell, below) while #453 still reports (the store through
  `q` weak-writes the cell `p` reads). A load of a summary
  element cell joins the constant-index element cells of the
  same object and their weak writes: a `copy` or a range reads
  the summary cell, and what a store at a constant index put
  there is part of what it reads. A sub-slice is a view
  object of its base at a constant offset where the low bound is
  constant, so an element store through the view and a load
  through the base meet in the base cell; a computed low bound
  makes the view's element cells the summary cell.
- **How the weak writes are kept.** The state does not materialize
  a cell per may-alias object. It keeps, per object type and cell
  path, the weak writes by writer object, and a load joins the
  writes of every writer but its own object, and of a known-site
  writer only when the cell read is an unknown object's; the
  provenance of an object is read the same way from the weak
  provenance writes of its type. That is the fan-out above with
  the unmaterialized cells left unmaterialized, which the Lean
  header warns against dropping: nothing is dropped, the write is
  kept once per writer instead of once per alias, and a cell
  materialized later joins it at its first load. Two prices are
  stated. A must-write of a summary replacing a caller's cell
  does not clear weak writes from before the call, as the fan-out
  into that cell would have been cleared; the load still joins
  them, which can report. And the writers kept per type and path
  are capped: past the cap they collapse into one summary writer
  whose writes every load joins, including the writer's own
  object, which can report where a store through one parameter
  overwrites its own earlier store. The weak keys a state keeps
  are capped the same way: past the cap a weak write collapses
  into the summary key of its type, whose writes every load of
  that type joins, and a wide composite weak value collapses to
  `unknown`. The caps are precision bounds, not cutoffs in the
  verdict, and the corpus measurement reads whether they are
  reached.
- **Strong updates.** A store replaces its own cell, and an
  in-place `Ctx` replaces its object's provenance,
  only where the target is one exact cell or object: the address
  or receiver holds that one token alone (no `nil`, no `unknown`
  token, no second object), the path is a field or constant-index
  path, no goroutine or escaping closure may write it
  concurrently, and the object is one instance for the whole run
  or no other live reference may hold another instance of it.
  One instance is: an unknown origin that is a parameter, a free
  variable, or one unseen call outside a loop — a store through
  it overwrites that instance, and the weak writes cover its
  aliases, however many other references are live. Everything
  else needs the no-other-live-reference condition, where a
  reference through the same derivation chain as the address or
  receiver (the holder a field was selected from, the value a
  bound method was taken from) is the same instance and does not
  count, and any other live value, deferred call, or global or
  unknown cell that may reach the object does: a site in a loop,
  a site of another function (a holder a helper returns, whose
  other instances other calls made), an unknown origin that
  summarizes many instances (an unseen call in a loop, a value
  read from a channel, map or global, the generic unknown
  object), and a global, which is never strongly updated. This
  replaces the step-3 predicate, under which no unknown object
  was ever strongly updated and a returned site always was.
  `Event.Discard` never replaces the provenance: it joins
  `disabled` into its objects and, as a weak write, into their
  aliases, as the Lean domain does. A `Msg` on the discarded
  receiver still runs the event's hooks, so the provenance it
  had before `Discard` is still what a verdict on that receiver
  reads; `disabled` alone is the provenance only of a value
  whose every possibility is a discarded or nil event.
- **Summary application.** Joining a summary's may-writes into a
  caller is a write, and weak-writes its aliases through the same
  weak-write layer: the exit state's weak writes join the
  caller's, by writer. A must-write replaces a caller's cell or
  provenance only where that cell is exact in the caller under
  the strong-update predicate above — a cell of an object that
  may alias the argument but is not the argument's own cell is
  weak-written, never replaced, however exact its path is. The
  entry state of a callee is joined only with what it can reach:
  the cells and provenances reachable from its arguments and
  bindings and from globals, and the weak writes, which a load
  in the callee joins whether or not the writer is reachable.
  A cell of a caller-local object the arguments do not reach is
  not copied in; the callee cannot name it, and copying it is
  what made entry states grow package-wide on the corpus.
- **Where the Go domain differs from the Lean definitions.**
  `Logger.UpdateContext` with a callback of the package applies
  the callback's summary instead of joining `unknown` into the
  Logger and its aliases; the join is taken only when the
  callback cannot be seen. A `Ctx` argument that may be fresh
  and may be the context in scope still gives the source
  provenance alone (the step-3 fresh decision), where the Lean
  transfer joins `fresh` as well. Both are precision choices the
  shadow and oracle measurements read; neither is in the Lean
  statement yet.
- **State bounds.** The corpus run of step 3 did not finish
  topaz: it was killed for memory. The state is therefore kept
  to what is live, and the bounds that can change a verdict are
  stated here as precision bounds, not silent cutoffs. At a
  block entry, when a state holds more than a threshold of
  cells, cells of objects not reachable within a bounded depth
  from the live values, the deferred calls, the escaped
  closures, globals, and the cells the function has written are
  dropped; a deeper cell materializes as its initial unknown
  value at its next load and joins the weak writes. An entry
  state copies only the shallow reachable graph of a call —
  base and first-field cells, globals, and zerolog cells — and
  only in the first rounds and below a cell cap; the weak
  writes copied into an entry are those of the reachable and
  zerolog types, and past the first rounds only the zerolog
  types. A function is re-analyzed only when its entry state
  grew, a summary it applied changed, or an escaped literal
  appeared. Token sets are sorted slices shared between state
  copies; a value naming more than a cap of objects collapses
  to the unknown token, keeping `nil`. The weak layer is shared
  between state copies until a write copies it, and its writers
  and keys are capped as above, zerolog types keeping more
  writers apart because a summary writer joining context
  provenance into every alias is a miss, not a false positive.
  Past an object cap a new unknown origin is the generic
  unknown object of its type. The havoc of an unseen call joins
  `unknown` into the cells the state already holds and the base
  cell of each reachable object, without materializing every
  field cell of every reachable object — a field cell no store
  or load has materialized still holds its initial unknown
  value at its first load, and materializing them all is what
  made entry states grow without bound on topaz. The summary
  rounds are capped: a package whose summaries still change at
  the cap is judged on the state reached, which the corpus
  measurement records. These bounds can report where the
  unbounded state would not, and the weak-writer and entry
  bounds can also silence a report whose context provenance
  they join into an alias; the shadow measurement reads both.

### Step 5 decisions

Step 4 measured the price of the state bounds above, and it is
not only performance. The shadow diff is not reproducible:
repeated runs of the same commit give 187 and 333 `good` false
positives, because which weak writers and keys survive their
caps, which origins survive the object cap, and whether an entry
state is copied at all (`rounds < 3`, a cell cap) all depend on
map iteration order. A bound whose effect depends on iteration
order is not a precision bound that can be measured, so step 5
removes the order-dependent bounds and buys the state size back
with two slicings that do not depend on order. The transfer
rules themselves do not change; what changes is which values,
cells and functions the state holds at all.

- **Relevance.** A type is relevant when a value of it may carry
  what the verdict reads: a zerolog Event, Logger or Context, a
  context (its freshness), a func value (its summary writes), an
  interface (it may hold any of those), or a composite, pointer,
  slice, map or channel that may hold a relevant value. The
  state holds no token, cell, weak write or provenance for an
  irrelevant type; a basic value is kept only as a constant, for
  branch and index folding, in its own cell and with no weak
  write. This is closed under containment, so a relevant object
  kept alive only through an irrelevant value cannot exist: the
  container that holds it is relevant by construction, except
  through `unsafe`, whose conversions retype to an unknown
  origin as before. A value of an irrelevant type converted to a
  relevant nil-able type — a concrete error pointer boxed in
  `error` — retypes to an unknown origin too: it holds no token
  of its own, and joining the empty value with a nil return made
  the error branch of the caller unreachable. Havoc, weak writes and provenance writes
  likewise reach only relevant objects, and provenance only
  zerolog-typed ones.
- **Demand.** Only functions reachable from a function with a
  context in scope (the roots the checker reports from), plus
  `init`, are analyzed. A declared function enters the analysis
  when a reachable function calls it, takes its value, or a
  literal of it escapes; its entry is the join of its calls and,
  when it escapes, of an unknown caller. Seeding every declared
  function unknown, as step 3 did, both costs the corpus (every
  package with one context analyzes every function in it) and
  pollutes the summaries reachable functions apply, with entries
  no caller in the package gives. A terminator in a function no
  root reaches is not reported by the current analyzer either,
  so demand changes no verdict there; what it must not lose is a
  callee a root reaches through a func value, an escaped literal
  or a global, which the call, escape and global rules below
  cover. Interface invokes stay unseen calls, as before.
- **Globals.** The cells of global objects, and the provenance
  of what they hold, join flow-insensitively into every entry
  state, iterated with the summaries: a Logger stored in a
  global by `init` or by another function is what a load in a
  root reads, joined with the unknown value it may hold from
  outside the package. Before step 5 no entry state held another
  function's global writes at all.
- **Materialized origins have a depth.** The unknown value a
  load of an unknown or global cell materializes is an origin
  one deeper than the cell's object; past a small depth, and for
  the generic unknown object, it is the generic unknown object
  of its type. Without this, `p = p.next` in a loop materializes
  a new origin object per iteration of the transfer and the
  state never stabilizes: the object cap was what stopped it,
  in iteration order. With it, origins are bounded by sites,
  parameters, calls and bounded-depth cells, and the object cap
  is a guard that the corpus must show never fires, like the
  round cap.
- **Must-write facts.** The may state above cannot say that a
  store through a Phi pointer, a global field stored on every
  branch, or an in-place `Ctx` call on a Phi receiver is the
  write a later read through the same token set sees: the cell
  and provenance joins keep the initial unknown value and the
  provenances the write replaced, because another reference may
  read a different target. Step 5 therefore adds guarded
  must-write facts beside the may state. A store records,
  under its address token set and the derivation identity of
  the address value, the value stored; a load through an
  address with the same token set and identity reads that
  value instead of the joined cells. An in-place `Ctx` or
  `Discard` call likewise records, under its receiver token
  set and identity, the provenance it sets, and a verdict or
  handoff on a receiver with the same token set and identity
  reads it. The identity is the derivation of the value,
  normalized through chain calls, conversions, field and
  tuple extractions, loads and field addresses of a place,
  and a Phi whose edges hold one choice. The two derivations
  of one place hold one identity: the field extracted from a
  loaded struct and the load of that field's address are the
  same choice, as are an element of a loaded array and the
  load of its address, so a Phi pointer put in a field and
  stored through is the write the read back through the field
  reads. A store into a place
  aliases the place's load identity to the stored value's
  identity, as a prefix for field loads through a copy. The
  alias names the cells of the place and of the place the
  value was read from, and a may-write to either drops it,
  as it drops a fact: after such a write the two places may
  hold different choices, however alike their token sets
  are. A helper that writes nothing keeps the alias, by its
  summary; one that resets the source place breaks it. A free
  variable's identity is the identity of the value it captures,
  recorded where the closure is made, so the holder a literal
  writes through is the holder its maker reads after the call; a
  literal made with two identities for one free variable keeps
  the free variable's own, and no fact crosses. The facts a call
  can reach cross into the callee's entry guarded as they were —
  a global field stored before an IIFE is what the literal
  reads — and intersect where entries join, so a fact only one
  call carries does not survive; a summary installs back only
  the facts it wrote on every path to a return, since a fact
  carried in is true at the call that carried it, not after
  every call. Two
  receives, two calls and two Phis are different identities
  however alike their token sets are, so a fact does not
  silence a read of another instance; a read through a subset
  or another reference does not use the fact and still sees
  the may state. A concurrent object may not guard, since a
  concurrent write may land between the write and the read.
  A provenance fact is not recorded for a loop site, whose
  later iteration is another instance a deferred verdict
  cannot tell from the first, nor for a receiver read through
  a global, which another goroutine may replace between the
  two reads. Facts intersect at a path join (the value or
  provenance joins where both sides wrote), so a write on one
  branch or one loop iteration does not become a fact at the
  merge or loop header. A may-write that may alias a fact's
  cells — a composite cell and its field cell, a summary
  element cell and a constant-index cell of one object — a
  provenance write to a may-alias object, a store of the
  guarded tokens into another place, havoc, an unseen call
  and a summary application invalidate the facts they may
  reach; a summary then installs the must-write facts present
  at all its returns. A store at a computed index makes a
  fact guarded by that index's identity, so a read at the
  same index in the same iteration reads it; map and channel
  stores make no fact, since which element they wrote is not
  the element a later read names. A fresh context stored in a
  global makes no fact either: a context in a global is `other`,
  not fresh, as the freshness rules above pin. This is a
  refinement of the state, not a new verdict rule: the fact says
  only that this read is the write the same choice made.
- **Summaries accumulate.** A round's summary joins into the
  summary before it — exit state and return value join,
  may-writes union, must-writes intersect — as entry states
  accumulate over calls. Replacing it oscillates: the transfer
  is not monotone in the summary it applies, since a strong
  update or a nil refinement in a callee can take a token out
  of a cell one round and a recursive call put it back the
  next, and a package of mutually recursive converters then
  runs to the round cap with its state alternating. The
  accumulated summary is the least fixpoint of the same
  equations.
- **Bounds that remain.** A value naming more than a cap of
  objects collapses to the unknown token, keeping `nil`, and
  the collapse is sticky: a collapsed value stays collapsed
  under join, so the result does not depend on the order tokens
  arrived. The weak writers and keys, the entry copy and cell
  pruning of step 4 are gone: relevance and demand are what
  bound the state, and a summary's exit weak layer holds only
  the weak writes that function made, not the layer it inherited
  from its entry. Iteration order is sorted wherever a strong
  update, a first report or a queue order could otherwise reach
  the verdict, so the shadow and corpus numbers are reproducible
  run to run; that reproducibility is itself a gate measurement.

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
