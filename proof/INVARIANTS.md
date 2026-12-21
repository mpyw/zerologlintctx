# What the proofs claim

Each row is one claim, the theorem that holds it, and the check that ties the
model to the Go code. `proof/verify.sh` builds the proofs and checks that no
theorem uses an axiom beyond Lean's standard ones. The Go checks run with
`go test -tags leanmodel`, and `scripts/controls.sh` seeds a bug under each.

## The verdict merge (`ZerologLintCtx/Verdict.lean`, `internal/chain/verdict.go`)

| Claim | Theorem | Go check |
| --- | --- | --- |
| `all`, `some` and `or` are the folds of a two-argument merge | `all_eq_foldl`, `some_eq_foldl`, `or_eq_some` | `TestVerdictMergeAgreesWithLean` |
| The merge is commutative, associative and idempotent, so the order of the sources does not matter | `mergeAll_comm`, `mergeAll_assoc`, `mergeAll_idem`, `all_perm` | same |
| `neutral` is the identity of the merge, so it never turns a `no` into a `yes` | `mergeAll_neutral_left`, `mergeAll_neutral_right`, `mergeAll_no_left`, `all_cons_neutral` | same |
| `yes` only when every source that is not neutral is `yes`, and one is | `all_eq_yes_iff` | same |
| `no` as soon as one source is `no` | `all_eq_no_iff`, `all_eq_no_of_mem`, `all_append_eq_no` | same |
| `some` is the mirror of `all` | `mergeSome_eq_swap`, `some_eq_swap_all` | same |
| A terminator is reported unless the verdict is `yes`, so `neutral` is reported. A value with no source may be one whose stores the trace does not see, so a nil event read directly is `yes` instead (`nilDirect_needed`) | `reported_iff` | `TestVerdictMergeAgreesWithLean` (`verdictOf`) |

## A trace in progress is neutral (`ZerologLintCtx/Cycle.lean`, `internal/chain/memo.go`)

| Claim | Theorem | Go check |
| --- | --- | --- |
| In a graph of sources and `all` merges, the trace of a node answers from the sources it can reach, whatever the loops and the order | `trace_eq_yes_iff`, `trace_eq_no_iff`, `trace_eq_neutral_iff` | `TestTraceMemoAgreesWithLean` |
| The answer of a node is the merge of the answers of its edges | `trace_phi_eq` | same |
| Such a world exists, with a loop | `loopWorld_yes` | |
| Taking a trace in progress for `no` is wrong | `inProgress_no_wrong` | |
| Taking a trace in progress for `yes` is wrong | `inProgress_yes_wrong` | |
| The hypothesis is needed: with a `some` on the cycle, the answer depends on the entry point | `alt_cycle_entry_matters` | |
| The graph of the tracer has no `some` merge, so the claims above hold for it: the answer for a terminator is a function of the sources its receiver reaches | `Prog.graph_phiOnly`, `Prog.verdictAt_eq_yes_iff` | `TestOrCycleAgreesWithLean`, `TestProgramAgreesWithLean` ("through func literals", with several terminators) |

A cycle through `or` was found in the tracer (#408): a func literal that
returns its parameter, called in a loop on its own result. `traceReturns`
joined the value the func literal returns, traced through every call of it,
with the argument that this call passes, and the answer for a terminator
depended on the node of the loop the trace entered at, and on which
terminator the checker traced before. `traceResult` now takes a parameter
returned, or a chain of event methods on one, for the argument that this call
passes alone (`traceBoundChain`), so the model's graph has no `alt`.

`tracing.go` still merges with `some` at five call sites, through
`verdict.or`: a pointer parameter (`traceCommon`), a field or element address
(`traceCommon`), a value in a result loaded from memory in a func literal
(`traceBoundSources`, twice), and a result of a func literal that is not a
parameter it returns (`traceResult`). The model has none of them. Whether a
loop can close a cycle through one is open, and `Sound.Prov.sound` holds if
one does: it would cost a false positive, not a missed report.

## A silent terminator has context on every path (`Sound.lean`, `Value.lean`, `Prog.lean`, `Tracer.lean`, `Adequate.lean`, `Memory.lean`, `Silent.lean`)

A function is a list of blocks with Phis, calls of zerolog, calls of a func
literal that returns its parameter, stores and loads of memory, and closures
that capture variables, made and called, deferred, or passed on (`Prog`). A run keeps what each
instruction gave, and what each store left. `Tracer.lean`
makes the graph that the tracer walks from it, and the claim is about every
run, with any loops.

| Claim | Theorem | Go check |
| --- | --- | --- |
| A run owes the graph one earlier value for each Phi and each `alt`, and a fine one for each source of `yes` or `neutral`. Then a node the trace does not answer `no` for has a fine value in the run. No hypothesis on the merges, so it holds with an `alt` on a cycle | `Prov.sound`, `Prov.sound_top` | |
| A call that sets a context gives a value with it, unless it is given a fresh one (`Entry.results`, read from zerolog's effect, against `Entry.expected`, what the tracer is told) | `entails_source` | `TestLibraryModelAgreesWithLean` ties `expected` to `Classify` |
| A call the tracer follows to its receiver gives a fine value when the receiver's is, for each narrowing | `entails_receiver`, `results_some` | same |
| Every instruction of a run that is not of memory, and every Phi on entering a block, leaves what `Prov` asks | `exec_prov`, `phiEntries_fit`, `call_fits`, `litCall_prov` | |
| Two places that name one cell are not disjoint, so the walk never skips a store to the cell that a read sees. A store that the walk takes to write the whole place writes one cell | `Place.cover_ne_none`, `Place.cover_must_eq` | `TestProgramAgreesWithLean` ("through memory") |
| The walk back from a load, which ends at a store that writes the place on every run and goes on past one that may, finds the last store of every run, or the zero value of a variable that nothing wrote, or what the caller left | `MemInv`, kept by `RunInv.exec`, `RunInv.root`, `RunInv.store`, `RunInv.load`, `RunInv.block`, `RunInv.init` | same |
| A load is a Phi of what the walk finds, and the value it gives was stored by one of them | `load_fits` | same |
| A call of a closure goes to its body, and a read there that no store of the body reaches sees what the walk finds from each call: the walk from the call is among what the walk finds at the entry of the body | `Prog.topOf_call`, `RunInv.call` | `TestProgramAgreesWithLean` ("through closures") |
| The body returns to the instruction after the call, with the memory that the call left, which is the memory it had | `RunInv.ret` | same |
| A closure that is only deferred runs at each return after the `defer`, and a read in its body that no store of the body reaches sees what the walk back from the return finds, along the paths that pass the `defer`. A run owes that walk what each cell holds from the `defer` on | `DeferInv`, kept by `DeferInv.instr`, `DeferInv.block`, `DeferInv.defer`; `RunInv.pop` | `TestProgramAgreesWithLean` ("through deferred closures") |
| A closure that escapes may run at any point after it is made, and reads the instances of the variables it captured. A read in its body that no store of the body reaches sees what the walk back from where it is made finds, or what a store after that point left before the variable was made again. A run owes that walk what each cell of those instances holds from the `mkClosure` on | `EscInv`, kept by `EscInv.instr` (`EAt.skip`, `EAt.store`, `EAt.root`), `EscInv.block`, `EscInv.made`; `RunInv.escRun` | `TestProgramAgreesWithLean` ("through closures that escape") |
| Every run keeps `Prov`, `MemInv`, where each cell came from, where the run is in a closure, what it owes each `defer`, and what it owes each closure it made | `RunInv.step`, `Reach.inv`, `Reach.prov` | |
| **A silent terminator has context on every path**: when the trace of its receiver is `yes`, each value that any run gives it is nil or has a context, with events and Loggers held in fields, elements and behind pointers | `silent_sound` | `TestProgramAgreesWithLean` |

`TestProgramAgreesWithLean` reads the SSA that go/ssa builds of generated
functions into `Prog` and holds the analyzer to `verdictAt`, both ways, on
branches, loops, nil events, Phis, Output narrowing, fresh contexts,
`zerolog.Ctx`, func literals, closures that capture, called, deferred or
escaping, and memory: a struct, an array, a slice made by
`make` and what a pointer parameter points to, each holding events and
Loggers, with elements at a constant, at a parameter and at the counter of a
loop. A Logger that a variable holds is read the same way: a load, just before
the call that has a pointer receiver. With `Event.Ctx` calls it holds one way
only: the trace being `yes` must silence the analyzer, which also looks for a
`Ctx` call that changes the event in place, and may find context that the
trace does not. Where the model of that search reads the program, the group
holds it both ways, and `TestCtxInPlaceAgreesWithLean` does on programs made
for it (the next section).

### What a read of memory sees

A place is a root, which a variable that the function makes is (`root true`,
`ssa.Alloc` or `ssa.MakeSlice`) or what a pointer parameter points to (`root
false`), and the fields and elements selected from it. A store writes a place,
and a load reads one (`Prog.lean`). `Prog.table` is what a walk back from a
load finds, as `storesReaching` does: it ends each path at a store that writes
the place on every run (`must`), goes on past one that may (`may`), skips one
to another place (`none`), and ends at where the variable is made, whose zero
value is a nil event, which is `neutral`. A path that gets to the entry of the
function reads what the caller left, which is `unknown`.

| Selections | `Place.cover` of a store to the first, of a read of the second |
| --- | --- |
| Two fields, or two constant elements | `must` when equal, `none` when not |
| Two elements at the same parameter | `must` (`indexOnce`: it is one value wherever it is met) |
| Any other pair of elements, one at an index that is not a constant | `may` |
| A field and an element | `none` |

The program may not store a struct whole, and may not call anything that
writes memory: a call leaves memory as it was, which is the known limitation
of writes through another reference (#115).

A slice that `make` returns is `root true`, as a variable is: the walk ends
where it is made, and a read that no store reaches finds its zero value, a nil
event (`storesReachingPointer`, #411). The control is "a read of a slice that
no store reaches is a no". That holds only while the stores of the function
are the only writes of the slice, which the model takes for every program: the
function only indexes it, to load or store an element, or passes it to `len`
or `cap` (`storeMadeAndKept`). The exporter gives no other use of a slice. A
read of one that is passed to a call, copied into, sub-sliced, captured by a
closure, or has an element's address taken is a `no`, as before #411. The
control "a slice from make that escapes holds nil events" seeds that, and the
`memory` fixtures for a writer, `copy`, and a sub-slice catch it.

### What a closure sees

A closure is blocks of its own, flagged `clo`, whose entry has no predecessor.
`mkClosure` makes it, and `callFn` calls it, which runs the body and comes
back to the next instruction (`St.ret`, one frame deep). go/ssa gives the
closure the address of each variable it captures (a `FreeVar`), and the body
reads it by the id of the variable in the function that makes it. A read in the
body walks back to the entry of the body as in a function, and from there to
each call, as `walkToRuns` does for a closure that is only called: it starts
at the call and goes on from the block the call is in (`Prog.runSites`,
`Prog.topOf`). `RunInv.call` is why that is sound: the walk from the call is
among what the walk finds at the entry of the body, so `MemInv` holds there.

`wfClo` is what the exporter must give. A closure has no parameter and no
result, nothing makes or stores in its body, and it is not made in another
closure. It is called where it is written, by name, at least once, and every
use of it is a call (`closureRunsOf`). A variable that it captures may be
written before it is made, between its calls, and after, which is what the
guards below are about. The body writes none, since the tracer ignores what a
closure writes (the known limitation "Stores by a closure", in
`docs/ARCHITECTURE.md`). A captured context or counter holds nothing of the
chain, and the exporter leaves it out.

### What a deferred closure sees

A closure that is only deferred (`Op.deferFn`) runs at the returns of the
function: `Prog.step` keeps each `defer` that ran in `St.defers`, and at a
block of the function with no successor, the body of the latest runs and comes
back to the same place, where the next one runs. A read in the body walks back
to the entry of the body, and from there to the end of each block after the
`defer` that returns (`Prog.deferredOut`), as `walkToRuns` does with
`walkDeferred`. That walk keeps to the paths that pass the `defer`
(`Prog.dTable`): from the end of the block of the `defer`, it is the walk of
the function, and from another block, it takes only the blocks before it that
are after the `defer`. A path that gets to the entry skipped the `defer`, and
carries nothing.

`DeferInv` is why that is sound: from the `defer` on, what the last store to
each cell left is among what that walk finds from where the run is in the
function. Right after the `defer` it is `MemInv`, each step keeps it, and at
the return `RunInv.pop` turns it into `MemInv` at the entry of the body.

`wfClo` asks, of a deferred closure, what it asks of one that is called, and
that it is not called too, and that the blocks after each `defer` are closed
under the blocks they lead to (`Prog.afterClosed`). The exporter also refuses
a deferred closure that captures a variable declared in a loop: the tracer
reads it as one that escapes (`declaredInLoop`), which is not modeled, and a
run of the model would read the latest instance of the variable, not the one
the closure captured.

| Hypothesis | Without it | Theorem | Go check |
| --- | --- | --- | --- |
| A run returns from each call it makes, so a deferred body runs at a return | `e = l.Info(); defer g(); e.Object("k", obj); e = l.Info().Ctx(ctx)` is silent, and a panic in the marshaler runs `g` with `e` holding an event with no context | `deferredClosure_returns_needed` | `limitationDeferredClosurePanicInCall`, under `// ===== PANICS =====` in `testdata/src/zerolog/deferred` (the known limitation "Panics") |

### What a closure that escapes sees

A closure escapes when the function starts it with `go`, passes it to a call,
or stores it (`Prog.escapes`), or both calls and defers it (`Prog.escaping`):
`closureRunsOf` reads none of these as runs it can see, so the tracer reads a
captured variable in the body by `walkEscape`. Its body may run at any point
of the function after it is made, and more than once: `Prog.step` may enter
it at any point where the run is in the function, and the body comes back to
the same point (`Prog.escRuns`, `St.esc`). Each closure made keeps the
instance of each variable made last (`St.esc`), and its body reads those
(`St.cap`): a variable declared in a loop is a new one on each run of the loop,
and a goroutine started on an earlier run reads its own. A read in the body
walks back to the entry of the body, and from there takes what the walk back
from the `mkClosure` finds, and what each store that a run reaches from it
before the variable is made again may leave (`Prog.escOut`, `Prog.leftFwd`,
`Prog.fwdPt`), as `addStoresAfter` takes with `WalkFwd` for a variable declared
in a loop. A store after the variable is made again is to another variable.
For a variable not declared in a loop, that is every store after the
`mkClosure`, as `Positions.after` takes.

`EscInv` is why that is sound: for each closure made, what the last store to
each cell of the instances it captured left is among what that walk finds.
At the `mkClosure` it is `MemInv`. While the variable is the one it captured,
the run has not made it again, so each store is one the walk takes
(`EAt.store`). Once it is made again, a store writes another cell, so the
cells the closure reads keep what they hold (`EAt.root`). `RunInv.escRun`
turns it into `MemInv` at the entry of the body, for the instances it
captured. `wfEsc` asks that the blocks a run reaches from each `mkClosure`
before each variable is made again are closed under the blocks they lead to
(`Prog.fwdClosed`).

The walk counts each store after the closure, whenever the closure runs:
`go g(); e = plain` is reported, since the goroutine may run after the store.
A closure that is both called and deferred runs only at its calls and at the
returns, but the tracer still reads it as one that escapes. That is
conservative, and costs a false positive: `e = plain; g := func() {
e.Msg("x") }; e = ctxEvent; g(); defer g()` is reported, though each run sees
`ctxEvent`. The model's walk takes the walks from the calls and the returns
too, which add nothing in SSA, where the `mkClosure` dominates each call.

The exporter refuses a closure that is deferred, or both called and deferred,
and captures a variable declared in a loop. The tracer reads one that is only
deferred as one that escapes (`declaredInLoop`), and a body that a `defer`
runs in the model reads the latest variable, not the one it captured. A
closure that is only called reads the variables as they are at the call, which
in SSA are the ones it captured, since the `mkClosure` dominates the call.

| Hypothesis | Without it | Theorem | Go check |
| --- | --- | --- | --- |
| A body stores nothing (`Prog.wfClo`) | `e = l.Info().Ctx(ctx); g := func() { e = l.Info() }; g(); e.Msg("x")` is silent, and logs the event with no context that `g` stored | `closureStore_needed` | The known limitation "Stores by a closure", in `testdata/src/zerolog/closures` |

### Each guard of the tracer is needed (`Guards.lean`, `Cycle.lean`)

`Guards` (`Tracer.lean`) names the choices that the tracer makes on a program.
`Guards.real` is the tracer. Each row turns one choice off, and gives a program
that the tracer then gets wrong and the real tracer gets right.

| Wrong | Meaning | How the theorem shows it |
| --- | --- | --- |
| `Unsound` | Silent for a terminator that some path reaches with no context | A run (`Prog.runPicks`) that gives the terminator's event no context |
| `FalseAlarm` | Reports a terminator that has context on every path | The real tracer is silent, and `silent_sound` gives the context |

The control seeds the same bug in `internal/chain`. The test beside it must
catch it.

| Guard | Without it | Theorem | Control |
| --- | --- | --- | --- |
| A trace in progress is `neutral` (`memo.go:64`) | `no` reports every loop whose sources have context. `yes` accepts a cycle that no source feeds | `inProgress_no_wrong`, `inProgress_yes_wrong` | "a value in progress is a no" |
| A verdict is kept only while its frame is on the stack (`memo.go:69`) | A Phi found `yes` while another was in progress is `yes` again once that one is done, though it is `no` | `keepForever_wrong` | "a verdict kept for a frame is used once the frame is gone" |
| A nil event on a Phi is `neutral` (`tracing.go:227`) | `FalseAlarm` for `var e *Event; if c { e = ….Ctx(ctx) }` | `nilNeutral_needed` | "a nil event on a Phi is a no" |
| A call that returns nil, `Event.Discard`, is a nil event on a Phi (`tracing.go:227`, #406) | A false alarm for `if c { e = ….Discard() } else { e = ….Ctx(ctx) }`, which `TestDiscardAgreesWithLean` finds | (the guard above) | "a call that returns nil is no nil event on a Phi", "the model takes a call that returns nil for no nil event" |
| A nil event that a method is called on, or that is logged, is `yes` (`tracing.go:172`, `tracing.go:192`, #406) | `FalseAlarm` for `….Ctx(ctx).Discard().Msg("x")`, which logs nothing | `nilDirect_needed` | "a nil event that a method is called on is a no", "a call that returns nil, read directly, is a no" |
| Every edge of a Phi must have context (`tracing.go:266`) | `Unsound` for an event with context on one branch only | `phiAll_needed` | "a Phi merges with some" |
| A fresh context is no context (`tracing.go:198`) | `Unsound` for `.Ctx(context.Background())` | `freshNoCtx_needed` | "a fresh context counts as a context" |
| `Logger.Output` keeps only the stored sources (`tracing.go:72`) | `Unsound` for a Logger with `Context.Ctx`, past `Output` | `narrow_needed` | "a chain call keeps every source" |
| A source counts only when the state accepts it (`tracing.go:45`) | `Unsound`, the same program | `accepts_needed` | "a source counts in any state" |
| A call of a func literal is what that call passes (`traceBoundChain`) | `FalseAlarm` for `id(ctxEvent)` when `id(plain)` is called too | `litArg_needed` | "a func literal call is its returned parameter only" |
| A func literal parameter has context when every call passes it (`tracing.go:439`) | `Unsound` for a terminator on the parameter, when `id(plain)` and `id(ctxEvent)` are called | `argsAll_needed` | "a func literal parameter has context when one call passes it" |
| A store that writes the place on every run ends the walk (`store.go:2337`) | `FalseAlarm` for `h.a = plain; h.a = ctx; h.a.Msg()` | `mustStop_needed` | "a store that writes the place on every run does not end the walk" |
| A store that may write the place does not end it (`store.go:2334`) | `Unsound` for `arr[0] = plain; arr[n] = ctx; arr[0].Msg()`, with `n` 1 | `mayContinues_needed` | "a store that may write the place ends the walk" |
| A store to another field or element is not one of the values (`place.go:200`) | `FalseAlarm` for `h.a = ctx; h.b = plain; h.a.Msg()` | `disjoint_needed` | "a store to another field or element is one of the values the read sees" |
| The walk ends where the variable is made (`store.go:2322`) | `FalseAlarm` for a struct made in a loop, read before the store that follows it | `allocStops_needed` | "the declaration of a variable does not end the walk" |
| What a variable holds before a store is a nil event, `neutral` (`store.go:2322`) | `FalseAlarm` for `var h holder; if c { h.a = ctxEvent }; h.a.Msg()` | `zeroNeutral_needed` | "the zero value of a variable is not a nil event" |
| A path to the entry of the function reads what the caller left, which is a `no` (`store.go:2276`) | `Unsound` for `if c { q.a = ctxEvent }; q.a.Msg()` with `q` a parameter | `entryUnknown_needed` | "a path to the entry of the function carries nothing" |
| Every value that a read sees must have context (`tracing.go:373`) | `Unsound` for a field that holds a ctx event on one branch and a plain one on the other | `storesAll_needed` | "the stores that reach a read merge with some" |
| A nil event that is stored is `neutral` (`tracing.go:391`) | `FalseAlarm` for `if c { h.a = nil } else { h.a = ctxEvent }` | `nilStore_needed` | "a nil event that is stored is a no" |
| An element at a parameter is the same element wherever it is met (`store.go:2577`) | `FalseAlarm` for `arr[1] = plain; arr[n] = ctx; arr[n].Msg()` | `onceSame_needed` | "an index that is a parameter is not one value" |
| An element at a counter of a loop is not one value (`store.go:2577`) | `Unsound` for `arr[0] = plain; arr[i] = ctx; arr[j].Msg()`, with `i` 1 and `j` 0 | `manyNotOnce_needed` | "an index that a loop computes again is one value" |
| A variable that a closure captures holds what reaches its calls (`resolve.go:214`) | `FalseAlarm` for `e = ctxEvent; g := func() { e.Msg("x") }; g()` | `capturedKnown_needed` | "a variable that a closure captures is unknown to it" |
| A closure that is only called reads what reaches each call, not where it is made (`store.go:1897`) | `Unsound` for `e = ctxEvent; g := func() { e.Msg("x") }; e = plain; g()` | `atCalls_needed` | "a closure that is only called reads what reaches where it is made" |
| A closure that is called twice reads what reaches both calls (`store.go:1898`) | `Unsound` for `e = plain; g(); e = ctxEvent; g()` | `allCalls_needed` | "a closure that is called twice reads what reaches the last call only" |
| A closure that is only deferred reads what reaches the returns after the `defer` (`store.go:1893`) | `FalseAlarm` for `e = plain; defer g(); e = ctxEvent` | `deferAtReturns_needed` | "a closure that is only deferred reads what reaches the defer" |
| The walk back from a return keeps to the paths that pass the `defer` (`store.go:1955`) | `FalseAlarm` for `e = plain; if c { defer g(); e = ctxEvent }` | `deferThrough_needed` | "the walk back from a return after a defer takes every path" |
| A closure that escapes reads every store after it is made (`store.go:1843`, `addStoresAfter`) | `Unsound` for `e = ctxEvent; g := func() { e.Msg("x") }; go g(); e = plain` | `storesAfter_needed` | "a closure that escapes reads what reaches where it is made only" |
| The stores after a closure that escapes stop where its variable is made again (`store.go:2748`, `addStoresAfter`) | `FalseAlarm` for `for c { var e; e = plain; e = ctxEvent; go func() { e.Msg("x") }() }` | `loopStops_needed` | "the stores after a closure that escapes go on past where its variable is made again" |

The cycle section's hypothesis, that no `some` is on a cycle, is not a guard
of the tracer. `alt_cycle_entry_matters` shows what it costs when it fails.

### Not modeled

* Pointers that are not a variable or a parameter: a pointer that a Phi picks
  or that is read from memory (`storePointers`, `storesReachingPicked`), a
  global, and aliasing between two pointer parameters. The model gives each
  root its own cells.
* Struct values stored or copied whole (`copied`), composite literals, and
  anything that writes memory but a store: a call, a closure, or a callee
  (#115). A program that has one is refused by the exporter.
* Closures that are called by a variable, that are deferred and capture a
  variable declared in a loop, that have parameters or results,
  that write what they capture (`closureStore_needed`), or that are nested,
  and func literals that return more than their parameter. The exporter
  refuses them. A closure passed to a call is modeled only for a call that is
  given closures and nothing else.
* `Ctx` calls in place, past what the section below covers: an origin in a
  loop, the entry check, memory, closures and func literals next to a `Ctx`
  call. See "Not modeled yet" there.
* Dead-edge pruning (`LiveEdgeValues`) and the frame-scoped memo, which the
  model reads as the trace of `Cycle.lean`, without a memo.
* The guards of what is not modeled here, and of dead-edge pruning (roadmap
  step 5). Each waits for its model.

## A silent answer for `Ctx` in place (`InPlace.lean`, `InPlaceGhost.lean`, `InPlaceInv.lean`, `InPlaceSound.lean`, `InPlaceCosts.lean`, `internal/chain/event.go`)

`Event.Ctx` sets the context of the event it runs on, and returns that event
(zerolog `event.go:499-504`). A call whose result is not used gives the event
context too. When the chain of a terminator's receiver has none, the analyzer
looks for such calls (`eventCtxSetInPlace`, `event.go:265`).

`InPlace.lean` is that walk, as the analyzer does it, for a program of nil
events, calls and Phis (`Prog.silentAt`). A terminator is a `call` op of its
catalog entry. The run is `Prog.step` with a ghost beside it (`GReach`): the
event each value is, the state of each event, which `Ctx` calls change in
place, and whether a `Ctx` call given a fresh context has run on it. A
terminator logs the state of its event, not the snapshot its value holds
(`Ghost.logged`).

| Claim | Theorem | Go check |
| --- | --- | --- |
| The ghost agrees with the program: the event a value is is one of its sources, or the value may be nil. While no fresh `Ctx` call has run on an event, a snapshot with context means the event has it | `GInv`, kept by `GReach.ginv` | |
| At a point that the walk gets to with a value whose event is the origin `a`, `a` has context, or the chain has it and no fresh `Ctx` call has run on `a` | `FwdInv`, kept by `GReach.fwd` | |
| **A silent answer for `Ctx` in place is right**: when `Prog.silentAt` holds for a terminator, every run that gets to it logs an event with context, or a nil event | `inPlace_sound` | `TestCtxInPlaceAgreesWithLean`, both ways |
| The answer at any point is right for the event there, after every call that ran on it before the point | `inPlace_sound_at` | |
| The theorem is about programs that need the walk: one where the trace alone is not silent and the walk is | `inPlace_sound_applies` | |

`inPlace_sound` asks for a program with no loop, each value defined once
(`Prog.wfPlace`), and nothing of the events the receiver can be. It once
asked three things of them, each with a program in `InPlaceCosts.lean` on
which the analyzer was silent and a run logs an event with no context. The
walk now asks each of `Ctx` calls and Phi edges itself, and each program is a
theorem that the analyzer reports it, beside that run.

| What the walk asks | Before | Theorem | Issue |
| --- | --- | --- | --- |
| A `Ctx` call given the context in scope counts only on the event alone, never nil, or on the Phi the path carries or a value of its chain (`counts`) | `var e *Event; if c { e = o }; e.Ctx(ctx); o.Msg("x")` was silent, and a call on a Phi of two events counted for both | `inPlace_ctxOnNil_reported`, `inPlace_ctxOnTwo_reported` | #416 |
| A fresh `Ctx` call that can run on the event counts (`ctxCallOn`) | `o.Ctx(ctx); e.Ctx(context.Background()); o.Msg("x")`, with `e` a Phi of `o` and another event, was silent | `inPlace_freshOnTwo_reported` | #416 |
| An edge with context of its own ends a path only when no fresh `Ctx` call can run on the event (`isOther`, `freshCanRun`) | The walk ended the path at the edge, before the fresh call | `inPlace_freshEdge_reported` | #414 |
| Only the Phi the path carries decides its edges (`edgeCarries`) | A Phi edge from the iteration before dropped a path that the receiver does not take | `inPlace_loop_reported` | #423 |

No loop (`Prog.wfPlace`) stays a hypothesis: the ghost run enters each block
once, so each value is defined once. No program is known that the analyzer
gets wrong for want of it. The analyzer keeps the old count for a call or a
receiver read from memory, which the model has none of: the known limitation
"Events stored back".

Each guard of the walk has a control. No guard needs a Lean counterexample:
the differential test reaches each one but the chain of the carried Phi,
which the fixtures reach.

| Guard | Control |
| --- | --- |
| Without context in the chain, a path that gets to where the event is made fails the walk (`event.go:670`) | "a path that gets to where the event is made needs no Ctx call" |
| A fresh `Ctx` call on the event ends the walk (`event.go:663`) | "a Ctx call given a fresh context in place is passed over" |
| With context in the chain, the walk is skipped only when the function has no fresh `Ctx` call (`event.go:267`) | "a chain that has context keeps it past a fresh Ctx call in place" |
| A nil Phi edge does not carry the event (`edgeCarries`) | "a nil edge of a Phi carries the event" |
| An edge of another event does not carry it (`isOther`) | "an edge of another event carries the event" |
| An edge with context of its own does not carry it (`isOther`) | "an edge with context of its own carries the event" |
| ... unless a fresh `Ctx` call can run on the event (`isOther`, #414) | "an edge with context of its own ends a path before a fresh Ctx call" |
| Only the Phi the path carries decides its edges (`phisOf`, #423) | "a Phi edge counts for every Phi the path can lead back to" |
| A `Ctx` call counts only on one event (`counts`) | "a Ctx call in place counts for every event it can run on" |
| ... that is never nil (`counts`, #416) | "a Ctx call in place counts on a value that may be nil" |
| ... or on the Phi the path carries (`onCarriedPhi`) | "a Ctx call in place on the Phi the path carries does not count" |
| ... or on a value of its chain (`onCarriedPhi`) | "a Ctx call in place on a chain of the Phi the path carries does not count", against the `inplace` fixtures: the differential test seldom draws the shape |
| A call on a Phi of events counts for none of them, unless read from memory (`byMemory`, #416) | "a Ctx call in place on a Phi counts for each event the receiver can be" |
| A fresh `Ctx` call that can run on the event counts (`freshOn`, #416) | "a fresh Ctx call in place counts only on the event alone" |

`TestCtxInPlaceAgreesWithLean` generates functions with `pgregory.net/rapid`:
events made once, outside loops, held by aliases and chain calls, some
variables nil at first, and `Ctx` calls with their result unused, in branches
and loops. The exporter refuses a function with a `Ctx` call next to anything
the model does not have (`outsideInPlace`), and the test fails on one. Each
guard has a floor: a share of the terminators whose walk meets it
(`Prog.inPlaceMet`). A guard that drops an edge changes the answer only for a
walk that is silent with it, so the nil edge has a floor there too.

### Not modeled yet

* An origin in a loop. It needs the runs of `eventRuns`, and the exporter
  refuses it.
* The entry check, a source the function does not make. The exporter has no
  event parameter (`resolve` refuses a `Parameter`).
* Memory, closures and func literals next to a `Ctx` call. The exporter
  refuses them.
* A deferred terminator in a loop, in a branch, with no return after it, or
  with memory or closures next to it. The exporter refuses it
  (`outsideDeferred`, `outsideInPlace`), and the next section says why.

## The chain statement: a deferred terminator (`Chain.lean`, `internal/chain/event.go`)

`silent_sound` and `inPlace_sound` are per call: a terminator logs at its own
point, and a call before it that does not return ends the run before it logs.
They need no hypothesis about the calls before it.

A deferred terminator logs at the end of the run, the event as the whole chain
of calls on it left it. The analyzer checks it at each return after the
`defer` (`ctxSetAfterDefer`, `event.go:747`). `Prog.silentDeferred` is the
walk back from the end of each of those returns.

| Claim | Theorem | Go check |
| --- | --- | --- |
| **The chain statement**: when `Prog.silentDeferred` holds, every run that gets to a return after the `defer` logs an event with context, or a nil event | `deferred_sound` | `TestCtxInPlaceAgreesWithLean`, both ways |
| Checked where it is deferred, the terminator is a false alarm: every return has context | `deferredAtReturns_needed` | "a deferred terminator is checked where it is deferred" (`TestZerolog/deferred`), and "... against Chain.lean" (`TestCtxInPlaceAgreesWithLean`) |

`deferred_sound` asks what `inPlace_sound` asks, and that the run gets to a
return: each call before it returned.

| Hypothesis | Without it | Theorem | Go check |
| --- | --- | --- | --- |
| The run gets to a return | `defer e.Msg("x"); e.Object("k", obj); e.Ctx(ctx)` is silent, and a panic in the marshaler runs `Msg` with no context | `deferred_returns_needed` | The LIMITATION fixtures under `// ===== PANICS =====` in `testdata/src/zerolog/deferred` (the known limitation "Panics") |

`TestCtxInPlaceAgreesWithLean` holds `ctxSetAfterDefer`, which walks forward
from the `defer`, to `Prog.silentDeferred`, which walks back from each
return. Its generator defers terminators with no branch or loop around the
`defer`, and adds returns in branches. The exporter gives a deferred
terminator as a call where it is deferred, which reads its receiver there.
Each shape has a floor, a share of the deferred terminators: silent and
reported, an answer that is not the one where it is deferred, each way, and
more than one return after the `defer`.

The test found #427: the walk to the returns did not carry the receiver, so
a fresh `Ctx` call on a Phi of two events after the `defer` was passed over.
It is fixed, with the fixture `badDeferredMsgFreshCtxOnPhiAfterDefer`.

| Guard | Control |
| --- | --- |
| The walk from the `defer` carries the receiver, so a fresh `Ctx` call on its Phi counts (`event.go:763`) | "the walk to the returns after a defer drops the receiver" |
| A path that runs the receiver's Phi again with another event goes on without it, as the Phi holds the event of the next iteration there (`event.go:831`) | "the walk to the returns after a defer carries the receiver past its Phi" |
| The Phi run again keeps the deferred event when its edge is a Phi that took the receiver on the path (`event.go:828`) | "the walk to the returns after a defer drops the receiver past a Phi that took it" |
| Or when its edge is the source alone, made once (`event.go:831`) | "the walk to the returns after a defer drops the receiver at a Phi of its event made once" |
| An event made in a loop is not taken for the deferred one there (`event.go:843`) | "the walk to the returns after a defer takes an event made in a loop for the deferred one" |

Every guard but the first acts only for a `defer` in a loop: the Phi's
block dominates the `defer`, so a path from the `defer` back to the Phi goes
around a loop. The exporter refuses that shape, so no differential test
reaches it, and `deferred_sound` does not speak about it. The fixtures under
`// ===== DEFERRED TERMINATORS AND Ctx AFTER THE DEFER =====` in
`testdata/src/zerolog/deferred` hold them, such as
`goodDeferredMsgFreshCtxOnLoopPhiLaterIteration` and
`badDeferredMsgFreshCtxAfterLoopPhiFedBack` (#432).

The exporter refuses the shapes where the two walks need not agree
(`outsideDeferred`):

| Shape | Why |
| --- | --- |
| A `defer` in a loop | Each iteration defers a call of its own, and `deferred_sound` asks for no loop (`Prog.wfPlace`) |
| A `defer` in a branch, or a return after it that a path reaches without passing it | The model walks back along that path too, so it can report where the analyzer is silent. `deferred_sound` still holds: the model is the coarser one |
| No return after the `defer` | The model is silent, since no run gets to a return, and the analyzer reports (`badDeferredMsgNeverReturns`) |

## The trace state (`ZerologLintCtx/State.lean`, `internal/chain/tracing.go`)

| Claim | Check |
| --- | --- |
| `setsCtx` and `receiverState` are `traceState.setsCtx` and `receiverState` | `TestTraceStateAgreesWithLean`, on every input of the types |

## What zerolog does with a context (`ZerologLintCtx/Zerolog.lean`, zerolog v1.35.1)

| Claim | Theorem | Go check |
| --- | --- | --- |
| The catalog holds every function and method of zerolog that handles an Event, a Logger or a Context, 185 of them | `catalog_length`, `catalog_keys_nodup` | `TestLibraryModelAgreesWithLean` loads zerolog and requires each one |
| Only `Msg`, `Msgf`, `MsgFunc` and `Send` end an event chain | `terminators_exact` | same |
| Direct logging is `Print`, `Printf`, `Println` and `Write` of a Logger, and the log functions | `direct_logs_exact` | same |
| The calls that set a context are the four `Ctx` | `sources_exact` | same |
| Only `Logger.Output` narrows the sources | `only_output_narrows` | same |
| Every chain method of Event returns the event, but `CreateDict` | `event_chain_returns_self` | same |
| Only `Event.Discard` returns nil, and a call of it is a nil event | `nil_is_discard` | same, and the fixtures `*DiscardedOnOtherBranch` (#406) |
| Each entry cites a line of zerolog, and its result type | | the same test, against the loaded package |

`knownGaps` in `internal/zerologapi/lean_test.go` lists where `Classify`
differs from zerolog: `Context.CreateDict`, which carries the context. The test
fails when a gap closes.

## The abstract domain of the redesign (`ZerologLintCtx/Abstract.lean`, #454)

Step 2 of the migration in [Redesign](../docs/REDESIGN.md): the domain as
definitions, and the soundness statement. Step 4 refines the unknown
objects, as the shadow measurement asked: one unknown object per
unknown origin instead of one per type, with may-alias weak writes.
Step 5 is the proof, the differential test and the controls, below:
what is proved is stated exactly, and the statement is still a `Prop`
definition until the preservation part lands. The rest of this
section is the contract the Go prototype is written against.

| Definition | What it is |
| --- | --- |
| `Abstract.AObj`, `Abstract.Token`, `Abstract.ACell` | An abstract object per allocation site, and one unknown object per unknown origin — a parameter in `Prog` — of a type; a token is nil, an object, the address of a cell, or unknown; a cell is an object and the selections from it |
| `Abstract.mayAlias`, `Abstract.cellCover` | Two different objects of one type may alias when at least one is an unknown object: two parameters of one type, and a parameter and a known allocation site of its type; two sites never do. A store to a cell covers a may-alias cell at `may`, never `must`, however exact the paths are |
| `Abstract.Provenance`, `Abstract.MustContext`, `Abstract.DisabledAlone` | The context state of an object: `none`, `event`, `context`, `stored`, `fresh`, `disabled`, `unknown`; must-context is a non-empty subset of `{event, context, stored}` |
| `Abstract.AState`, `Abstract.AState.join` | What each value and cell may hold, the state of each object, each context value, and which values are defined; the join is pointwise union |
| `Abstract.transfer`, `Abstract.callTransfer` | One instruction form at a time; a zerolog call by `Entry.effect`. A store weak-writes every cell it may cover — the may-alias cells of the same-type unknown objects and known sites alike, so a store to a known site weak-writes the unknown objects of its type — and strongly updates its own cell only where `Abstract.strongStore` allows it and the address holds that cell alone: a variable that has not escaped and is not captured, or a pointer parameter, whose one instance the store overwrites. A load reads its own cell alone, every writer having weak-written it. An in-place `Ctx` or `Discard` weak-writes the provenance of the receiver's objects and their aliases, replacing it only where `Abstract.strongProvObject` allows it and the receiver must hold that object alone — a chain origin (`Abstract.chainOrigin`) is an object-making call's site, back through the calls that return their receiver and the in-place `Ctx` calls; a call that makes no object (an unrelated or nil result, a terminator) leaves no origin, so its result's updates join, as the Go domain's unknown token for such a result does; `Logger.UpdateContext` joins `unknown` the same way. A copy of an event whose receiver may hold the unknown token may be nil, as a copy of a nil event is nil, so its result holds the nil token beside the site object. An in-place call on a receiver that may hold the unknown token weak-writes every object, since the unknown token may hold any of them and `Prog` gives it no origin or type where the Go domain's typed unknown origin may-aliases only its type. An unseen call havocs what the state can reach and its aliases, and a reachable unknown token havocs every provenance and cell the same way |
| `Abstract.flow`, `Abstract.abstractStates` | The flow equations over program points — Phis on the entering edge, a called closure entered from its calls and left after each, a deferred closure entered from the returns, an escaping closure entered from and left to every point — and their least fixpoint, as the intersection of the pre-fixpoints |
| `Abstract.Silent`, `Abstract.silentAt` | A terminator is silent when every token its receiver may hold is nil, an object that must have context, or an object `disabled` alone |
| `Abstract.CStep`, `Abstract.CReach` | A concrete semantics beside `Prog` that can alias: object identity and a heap `Event.Ctx` and `Event.Discard` change in place, two pointer parameters that may hold one instance, a call that writes any cell, and a closure that captures the instance of its iteration and may store |
| `Abstract.Soundness` | The statement: for a `Prog.wf` program of the exporter's shape (`Abstract.Shape`) whose terminator receivers keep the type discipline (`Abstract.ReceiverTyped`), every run, and every terminator or direct log call it reaches with a defined receiver, a silent abstract state at that point logs an event that is nil, disabled, or carries the context. A `Prop` definition, not a theorem; nothing may use it as a fact until the preservation proof lands |
| `AbstractExec` (`zlcmodel` `"abstract"`) | The domain over finite sets, iterated in sweeps joined into the states reached so far, until a sweep adds nothing; past the sweep cap there is no verdict. The cells are those of a variable the function makes and of a pointer parameter, at the paths its addresses name and their prefixes. A settled state is a pre-fixpoint on the part a verdict reads, so a silent verdict there is silent in `abstractStates` by Park induction; that the finite iteration is the flow equations is by construction and by the differential test, not by a theorem yet |
| `AbstractSound` | The proof so far, lemma by lemma: the order and join; Park induction (`component_le_abstractStates`); each flow component below the flow; closed states; monotonicity of every transfer and flow component, where a run gives it — a store from a closed state, a `Ctx` or `Discard` call whose receiver holds a token in the smaller state, the strong updates not being monotone on arbitrary states; token discipline at the fixpoint (a root holds its own address alone, a `mkClosure` its own object, an `unknown` the unknown token, a `nilConst` nil); and the holder-based invariant the preservation proof preserves (`Holder`, `Alpha2`, `Inv`): a silent holder logs fine, an address holder reads the cell it names, a root holder reads every cell of its instance, an address held anywhere (`Holder2`: a value, any written cell, a frame, a deferred or closure snapshot) reads every cell of the instance it names at any path, in some-token form with an unknown-token alternative (`Alpha2`'s last clause) — what havoc needs to spoil a silent event reached through a struct field whose field-address id the program may not contain, with ghost state for executed points and closure epochs (the exception witness records the instance's epoch as the site's allocation epoch, at most the body's current epoch: entering the body again increments the epoch past the allocation), the exception a strong update is about to make fine (`exceptionLatest`, `chainLatest`, `holderFine` — the holder-fine exception object need not be strong, and the exception-latest witness may instead be `unknown` provenance a havoc joined, since a havoc that changes a holder's heap leaves it silent but for an object, strong or not, whose provenance it spoiled), holder fine and the exception witness for any written cell (`holderFine2`, `exceptionLatest2`, with `alphaCellsToken` reading a cell's content token at any path: a snapshot root's cell still holds its content after the root variable is made again, when the cell is no longer loadable through the current root instance), a value at a deferred return holding a return-point token (`valsCurrentToken`), generic closure-body entry transport (`Inv.step_entry`: snapshot roots as environment, caller as frame, entry state joining the state the body is entered from), preservation for `enter`, `skip`, `nilConst`, `litCall`, `mkClosure`, `deferFn`, `load`, `store`, `root` and `unknown`, and holder fine and the exception witness read on the return point's tokens at a return where a deferred body has run (`holderFineCurrent`, `exceptionLatestCurrent`, the frame a body is entered with from there holding those tokens alone; on a subset of a holder's tokens in general the reading is false), and reachability for havoc (`holderReach`, and `Inv.reachTok_of_CReachVal`: a concretely reachable value holds a reachable token, by the address-holder cell reading). The invariant at the entry of a run is proved (`Inv.initial`), as are holder transport to a larger abstract state and of the whole invariant where a step changes neither heap nor relation (`Inv.transport`), path correspondence, transfer definedness and value discipline, reachability and silence transport, where a token a transfer gives a value or a cell comes from, where definedness in the flow comes from, that `Prog.following` is closed under successors, and that a holder holds a token of its value and its tokens and the point tokens of its id or cell have a provenance. Following the PR #455 re-review, `Soundness` is closed end to end on the fragment whose preservation is proved (`soundness_fragment`: straight-line code with Phis, stores and strong updates included, no closures, calls or havoc in the run, a terminator call standing only as the observation point), and the fragment widens one construct at a time from there: zerolog `call` by `CallEffect` (`AbstractCall`: the call step's
transport with what the call wrote as hypotheses, `Inv.step_call_aux`,
and with the relation unchanged where the call makes no object,
`Inv.step_call_same_R`; a call that gives no result leaves its id
undefined, `CStep.call`'s definedness, since the stale value it
leaves in the environment is no value the program can read — the
exporter gives a no-result call's id no reader), then
`callFn`/`popDefer`/`escRun`/`ret` through `Inv.step_entry`. `Soundness` as a theorem for the whole language is the remaining part |

The hypotheses are in the header of `Abstract.lean`: a deferred call
runs at a return and no panic runs it earlier, a sent event keeps its
context, the `fresh` flag of a call is accurate, and `Entry.effect` is
what a zerolog call does to the context. The per-origin unknown objects
add three: `mayAlias` over-approximates concrete aliasing, so objects
of different types and two allocation sites never alias, and a global,
a channel or map value and an unseen call's result are unknown origins
only with an origin and a type that keep that true; an unknown origin
is one concrete instance for the whole run, as a parameter is, so an
origin that summarizes many instances — received or returned in a
loop, read from a global other code writes — needs the site conditions
for a strong update instead; and every write weak-writes its aliases
or havocs what it can reach, summary application in the Go domain
included, which is what lets a load read its own cell alone. What
`Prog` cannot say yet is recorded at the definition it limits: no
branch condition, so nil-check refinement is defined and not applied;
no type on a root, so every pointer parameter is an unknown origin of
the one untyped `other 0`, each its own object, all may-aliasing each
other and every variable the function makes; no unknown object for a
parameter event, which is still the unknown token, so the strong
provenance update of an unknown object is the typed domain's; no
context value, so a call carries the `fresh` flag; a func literal only
returning its parameter; an unseen call with no arguments, whose havoc
is over what the state can reach and its aliases; and a deferred
terminator only as a terminator in a deferred closure's body.

Step 5 records the hypotheses the statement now carries, beyond the
ones above, each with the shape that makes it necessary. A closure
is entered only where its own `mkClosure` holds it:
`CStep.callFn`, `deferFn` and `escRun` require the closure value to
be held by the `mkClosure` id that made it, because an unseen call
(`Op.unknown`, or a call whose effect is `unrelated`) can otherwise
fabricate a closure whose captured environment no transfer joined,
whose terminator then logs without the context in a state the flow
calls silent; the statement as first written was false on that
shape. The Go side must keep it: a closure is called, deferred or
run only where the exporter sees the `MakeClosure` itself, which is
its shape today, a call through a variable being refused; a shape
that calls a closure through a variable needs its own entry
equations before it is checked. The snapshot a `mkClosure` takes
holds only the roots its body captures (`capturedBy`), each the
address of the captured variable, as go/ssa gives a closure the
addresses of its free variables; a body that read a captured event
by value from the snapshot would log the plain event it captured in
a state the entry join calls contextual, so the exporter must keep
captured variables as roots the body loads through.

`Abstract.Shape` is the exporter's shape the proof reads: every
operand is read in the region that defines it or is derived; an id
is defined in one region; `mkClosure`, `callFn` and `deferFn` stand
in the function, not in a closure body, and every closure block
belongs to a body some `mkClosure`, `callFn` or `deferFn` names; a
func literal's parameter receives function-region values, and no
func literal is called in a closure body and no operand there is a
func-literal parameter — a chain value made in a body and passed
to a literal would otherwise keep the plain event of an earlier
entry in the parameter while a strong `Ctx` in a later entry
replaces the site's provenance; and each instruction and each Phi
stands at one point, as go/ssa gives each instruction once — a
strong update at a site listed twice could replace the provenance
of an instance the first listing made and a holder still holds;
an edge stays in its region, and a block is in one closure body —
two bodies sharing a block would let a value one body made be read
in the other under the first body's tokens; and a predecessor is in
the block's region, since the flow joins a predecessor's exit state
into the block, so a predecessor in another region would carry its
tokens into a closure body past the entry equations — go/ssa gives
`Preds` as the inverse of `Succs`, which the exporter copies.
`Abstract.ReceiverTyped` is the receiver type discipline: a
terminator's or direct log call's receiver, where a run reaches it
defined, is nil or an object, never a closure, an address or a
context, whose token a weak in-place write could otherwise make
must-context; the Go side keeps it by the receiver's SSA type,
`*Event` or `Logger`, fabrication in `CStep` being read as typed by
the id or cell it fills.

An unseen call writes only what it can reach in the current frame
(`Abstract.CReachVal`): a defined value, a cell of an instance whose
address it holds at any path, and a captured root of a closure
snapshot a `mkClosure` id of the current frame holds. A closure
value fabrication gives a run — an unseen call's result, a load of
what one stored — carries no snapshot the analysis joined, and its
token is the unknown token, whose havoc spoils every provenance;
only where a `mkClosure` id holds the very snapshot are its
captured roots reachable for a write, which is the snapshot
`Abstract.Shape` and the entry equations describe. The abstract
reachability havoc reads (`Abstract.ReachTok`) is the same shape:
a defined value's tokens, and the tokens in every cell of an
object whose address is reachable, and of every object it may
alias, at any path — an unseen call given a pointer to a struct
reaches every field, not only the field the address names, and
the Go domain's reachable-object closure reads the same cells.
An object-making call joins nil into its site's cells, the zero
value of each field of the object it makes, as `Op.root` does for
a variable.
A caller frame's local it does not change unless captured or shared
through such a cell, and a deferred snapshot only through the
closure value holding it. Without it the statement is false on a
body that redefines the id a frame holds and then calls unseen
code, whose havoc in the body's state cannot spoil the frame's
object; the Go side keeps it by the same reachability an unseen
call has in Go, where a stack local of another invocation is not
accessible without a shared reference.
`Abstract.Shape` also asks a Phi's edge operand to be defined at
its predecessor's exit in the abstract state. go/ssa gives the
operand defined in the predecessor's region dominating it and the
exporter copies the edges in predecessor order; the clause is the
may-definedness consequence the proof reads, without which a frame
value a Phi redefines could persist in tokens whose definedness no
entry state records.
Two model conditions the proof found are recorded at their
definitions. `Logger.UpdateContext` changes a Logger's fields, not
its context, so `CallEffect.updatesInPlaceObj` keeps the object's
source and disabled state; an arbitrary source would let a receiver
the analysis cannot name strip the context from an event another
holder holds silently. And a site object's provenance is `none`
from the entry (`initialState`): the object a call makes, a
variable and a closure are plain until a write the analysis sees
gives them context, and a weak in-place write through an alias
joins its source into that `none`, never into an empty provenance,
which the source alone would make must-context for an object the
call did not run on.

The differential test (`lean_abstract_test.go`) holds
`internal/abstract` to the Lean domain on generated programs in six
fragments, each with a tight budget of verdict differences in each
direction where the domains are recorded to differ: the Go domain's
typed unknown origins and weak-write layer against `Prog`'s unknown
token and `cellCover`, its strong update of the one object a
variable holds against the Lean weak provenance join, its summary
application against the Lean whole-exit-state join, and its escaping
interference against the Lean escaping entry and writes. A
difference past the budget fails, and the controls in
`scripts/controls.sh` seed a bug in a Go transfer and in the Lean
finite iteration each way — a fresh context or no context counting
as context, `Logger.Output` keeping the context or every
provenance, a store weak-writing no may-alias cell, a `Ctx` call
that returns a copy setting no source — and require the test to
catch it.
