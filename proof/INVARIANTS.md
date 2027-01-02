# What the proofs claim

Each row is one claim, the theorem that holds it, and the check that ties the
model to the Go code. `proof/verify.sh` builds the proofs and checks that no
theorem uses an axiom beyond Lean's standard ones. The Go checks run with
`go test -tags leanmodel`, and `mutpatch` seeds a bug under each, from `mutants/`.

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
| The graph of the tracer has no `some` merge, so the claims above hold for it: the answer for a terminator is a function of the sources its receiver reaches | `Prog.graph_phiOnly`, `Prog.verdictAt_eq_yes_iff` | `TestOrCycleAgreesWithLean`, `TestProgramAgreesWithLean` ("through func literals", with several terminators), `TestTraceOrderDoesNotMatter` |

A cycle through `or` was found in the tracer (#408): a func literal that
returns its parameter, called in a loop on its own result. `traceReturns`
joined the value the func literal returns, traced through every call of it,
with the argument that this call passes, and the answer for a terminator
depended on the node of the loop the trace entered at, and on which
terminator the checker traced before. #437 took a parameter returned, or a
chain of event methods on one, for the argument that this call passes alone,
so the model's graph has no `alt`. The same cycle went on through the `or`
for a parameter returned through a struct (#441).

The tracer now sums up each func literal once for every call
(`summarizeLiteral`): the sources of what it returns, with each parameter,
and each read of one from memory, left for the call to fill in. A call's
result is `all` of those sources, with its own arguments (`traceLiteralSource`),
and no `or` is left on that path. A pointer parameter returned is what the
func literal's stores that reach the return left there, or what this call
passed there. Func literals that call each other, or one that calls itself,
make a group, a strongly connected component, which is walked as one: each
summary in it once a pass, until no summary in it gains a source. So the
cost grows with the size of the group, not exponentially. That is a walk of the source code, not a trace, so it
has no verdict in progress and no memo, and its answer does not depend on
which terminator asked first: `TestTraceOrderDoesNotMatter` holds the
analyzer to the same answer for each terminator, alone and with the others.
The model's `litCall` is the case of a func literal that returns its
parameter, whose summary is that one hole. The model has no summary for a
func literal that does more (see Not modeled below).

`tracing.go` still merges with `some` at two call sites, through
`verdict.or`: a pointer parameter and a field or element address, both in
`traceCommon`. The model has neither. Whether a loop can close a cycle
through one is open, and `Sound.Prov.sound` holds if one does: it would
cost a false positive, not a missed report. No test looks for one. The
fixtures reach both calls, with a pointer picked from more than 16, and no
generated program does.

`TestTraceOrderOfGeneratedPrograms` holds the rest of the tracer to the same
rule on generated programs that mix memory, func literals, closures and `Ctx`
calls: the answer for each terminator is the one it has alone. Its mutant is "a
verdict kept for a frame is used once the frame is gone, on generated programs".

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
| A deferred closure reads the instances of the variables it captured. For a variable declared in a loop, a read in its body sees what the walk for a closure that escapes finds from where it is made. For any other variable, the captured instance is the latest, since a run makes such a variable once at most | `LoopInv`, kept by `LoopInv.instr`, `LoopInv.root`, `LoopInv.block`, `LoopInv.closure`, `LoopInv.defer`; `RunInv.pop` | `TestProgramAgreesWithLean` ("through closures that escape") |
| A closure that escapes may run at any point after it is made, and reads the instances of the variables it captured. A read in its body that no store of the body reaches sees what the walk back from where it is made finds, or what a store after that point left before the variable was made again. A run owes that walk what each cell of those instances holds from the `mkClosure` on | `EscInv`, kept by `EscInv.instr` (`EAt.skip`, `EAt.store`, `EAt.root`), `EscInv.block`, `EscInv.made`; `RunInv.escRun` | `TestProgramAgreesWithLean` ("through closures that escape") |
| A nested closure that escapes may run after the body that made it returns. A read in its body sees what the walk for a closure that escapes finds from each call of that body: what reaches the call, or what a store after it left. A run owes that walk what each cell holds from the call on | `EscInv` (`Prog.escFrom`), kept by `EscInv.call` and the rows above; `Prog.mem_lateTop`, `RunInv.escRun` | `TestProgramAgreesWithLean` ("through nested closures that escape") |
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
event (`storesReachingPointer`, #411). The mutant is "a read of a slice that
no store reaches is a no". That holds only while the stores of the function
are the only writes of the slice, which the model takes for every program: the
function only indexes it, to load or store an element, or passes it to `len`
or `cap` (`storeMadeAndKept`). The exporter gives no other use of a slice. A
read of one that is passed to a call, copied into, sub-sliced, captured by a
closure, or has an element's address taken is a `no`, as before #411. The
mutant "a slice from make that escapes holds nil events" seeds that, and the
`memory` fixtures for a writer, `copy`, and a sub-slice catch it.

### What a closure sees

A closure is blocks of its own, flagged `clo`, whose entry has no predecessor.
`mkClosure` makes it, and `callFn` calls it, which runs the body and comes
back to the next instruction (`St.ret`, and `St.back` for a nested closure, see
"What a nested closure sees"). go/ssa gives the
closure the address of each variable it captures (a `FreeVar`), and the body
reads it by the id of the variable in the function that makes it. A read in the
body walks back to the entry of the body as in a function, and from there to
each call, as `walkToRuns` does for a closure that is only called: it starts
at the call and goes on from the block the call is in (`Prog.runSites`,
`Prog.topOf`). `RunInv.call` is why that is sound: the walk from the call is
among what the walk finds at the entry of the body, so `MemInv` holds there.

`wfClo` is what the exporter must give. A closure has no parameter and no
result, nothing makes or stores in its body, and it is made in another closure
only as a nested closure (`Prog.innerOk`). It is called where it is written, by name, at least once, and every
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

The body reads the instances that the closure captured: a `defer` keeps, in
`St.defers`, those that the latest closure made of its body captured
(`St.esc`), and the body runs on them (`St.cap`). A variable declared in a
loop (`Prog.inLoop`, `declaredInLoop`) is a new one on each run of the loop,
so a closure deferred on an earlier run reads its own variable, while the
walk back from a return meets the stores of the last run first. The tracer
reads such a variable as it reads one in a closure that escapes
(`walkToRuns`, `store.go:1926`): what reaches where the closure is made, and
the stores after that before the variable is made again (`Prog.deferredOut`,
`Prog.escSite`). `EscInv` keeps that walk for the captured instances.

For a variable not declared in a loop, the tracer walks back from the returns,
which `DeferInv` keeps for the latest instance. `LoopInv` is why that is the
captured one. Once a run has made such a variable, it is after the
declaration (`Prog.afterPt`), so it never makes the variable again, since the
declaration is not after itself. So each closure made, and each `defer` that
ran, has the latest instance of it, or none.

`wfClo` asks, of a deferred closure, what it asks of one that is called, and
that it is not called too, and that the blocks after each `defer` are closed
under the blocks they lead to (`Prog.afterClosed`). `wfLoop` asks that the
blocks that follow the block of each variable are closed under the blocks they
lead to (`Prog.followClosed`). A run makes a variable only where the graph has
it (`Prog.pointOf`), as it reads one.

A `defer` runs the body of the closure that its `mkClosure` made last
(`St.esc`). A run that gets to a `defer` with none made gets stuck there
(`Prog.stepIn`), and its later steps are not in `Reach`, so `silent_sound` would
say nothing of them. go/ssa never builds such a program, since the `MakeClosure`
dominates the `defer` that uses it. `wfDefer` says so: every path from the
entry to a `defer` makes its closure first (`Prog.unmadeBlocks`). No proof
reads it, and it excludes only programs that go/ssa does not build. zlcmodel
checks it, with the rest of `wf`, on every program the differential test gives
it.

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

A closure that is deferred, or both called and deferred, reads a variable
declared in a loop as the one it captured (see "What a deferred closure
sees"). `loopClosure` makes both kinds, so the differential test holds the
analyzer to each. A closure that is only called reads the variables as they are at the
call, which in SSA are the ones it captured, since the `mkClosure` dominates
the call.

| Hypothesis | Without it | Theorem | Go check |
| --- | --- | --- | --- |
| A body stores nothing (`Prog.wfClo`) | `e = l.Info().Ctx(ctx); g := func() { e = l.Info() }; g(); e.Msg("x")` is silent, and logs the event with no context that `g` stored | `closureStore_needed` | The known limitation "Stores by a closure", in `testdata/src/zerolog/closures` |

### What a nested closure sees (`Nested.lean`)

A closure that is made and called in the body of another, and only called
there, is nested (`Prog.innerOk`). So is one only deferred there
(`NestedDefer.lean`), or only passed on there (see "What a nested closure that
escapes sees"). The variables it captures are ones that the
outer closure captures in turn, so the model reads them by the same ids. A call
of it from the body keeps the place after the call in `St.back` and leaves
`St.ret`, so the run returns to the body and then to the function. Its body
reads the instances that the outer body reads (`St.einst`): those the outer
closure captured, when it escaped or was deferred.

A read in the nested body walks back to its entry, and from there to each call
in the outer body (`Prog.runSites`). A walk that gets from a call to the entry
of the outer body goes on from where the outer body runs: its calls, the
returns after its `defer`, or where it is made when it escapes
(`Prog.topOf`, `Prog.topOfW`). That is what the analyzer does: the walk in the
outer body reaches its entry (`reachEntry`) with the variable the outer
closure captures, and `yieldStored` resolves that by `yieldFreeVar`, for the
outer closure (`Guards.nestedRuns`).

`RunInv.callIn` is why that is sound: the walk from the call is among what the
walk finds at the entry of the nested body (`Prog.topOf_callIn`). A block that
calls a closure is in a closure that is not nested, so its calls are in the
function, and the top of the block of the call is the same either way
(`Prog.topOf_callBlock`). `BackInv` keeps `MemAt` at the place after the call
until the nested body returns there (`RunInv.retIn`), since no body stores.

`wfClo` asks, of a nested closure, that it is made in a body, and only called,
only deferred, or only passed on in that same body, and that its own body
makes, calls and defers no closure. So a closure is one level deep at most, and
two frames are enough. A nested closure that is both called and deferred, or
passed on and run there too, is refused by the exporter.

`wfClo` used to accept a nested closure that is made in one body and called in
another. go/ssa never builds that, since a closure that is not passed on is
used only where it is made. `innerOk` now asks for one body
(`Prog.bodyEntry`). No proof reads it. It excludes only programs that go/ssa
does not build, and zlcmodel checks it on every program it is given.

### What a nested closure that is deferred sees (`NestedDefer.lean`)

A nested closure may be only deferred in the body that makes it. A `defer` of
it keeps it in `St.bdefers`. When the body gets to a block with no successor,
the body of the latest runs, with `St.back` at the return, and comes back
there, where the next one runs. Then the body returns to the function. The
nested body reads the instances that the outer body reads, which do not change
while that body runs, so `St.bdefers` keeps none.

A read in the nested body walks back to its entry, and from there to the
returns of the outer body after the `defer`, along the paths that pass it
(`Prog.deferredOut`, `Prog.dTable`), as `walkDeferred` does: `storeReturnsAfter`
takes the returns of the function that the `defer` is in. A walk that gets to
the entry of the outer body goes on from where that body runs, which
`Prog.dTable` takes as what the walk finds at the top of the block of the
`defer` (`Prog.topOne`, `Guards.nestedRuns`). A variable that the outer body
captures is a `FreeVar` there, which `declaredInLoop` never takes for one
declared in a loop, so the walk for a variable declared in a loop is the walk
from the returns too.

`BDeferInv` is why that is sound. From the `defer` on, what each cell holds is
among what that walk finds from where the run is in the outer body
(`St.bpt`). Right after the `defer` it is `MemAt` (`Prog.topOf_callBlock`).
Each step in the body keeps it, and a nested body keeps where it comes back to.
At a return of the outer body, `RunInv.popIn` turns it into `MemAt` at the entry
of the nested body. A body stores nothing, so only where the run is changes.

A body stores nothing, so in a body the walk from the returns, the walk from
the `defer`, and the walk from the calls all find the same, when each gets to
the entry of the body. So `Guards.deferAtReturns` and `Guards.deferThrough`
have no program where they matter for a nested closure. What matters is that
the walk finds the returns of the body, which the mutant "the walk to the
returns after a defer in a closure finds none" seeds, and that it goes on from
where the body runs (`nestedRuns_deferred_needed`). `nestDeferWorld_fine`
shows that `wf` accepts such a program, and that `silent_sound` covers it.

The exporter gives the recover block of a closure that defers as a block of the
function. A run never enters it: no block leads to it, and the model has no
panics. A block of a body that no block leads to is the entry of a closure
(`Prog.wfClo`).


### What a nested closure that escapes sees (`Escape.lean`)

A nested closure may be only passed on in the body that makes it: started with
`go`, passed to a call, or stored (`Prog.escapes`). It may run after that body
returns, at any later point of the function. The model has it in the body of a
closure that is only called (`Prog.madeInCalled`). A call of that body from the
function counts each such closure that the body makes as made there
(`Prog.escMadeIn`), with the instances made last, which are what the body
reads. `Prog.escRuns` then runs its body at any point of the function, as for a
closure made in the function. While the outer body runs, memory is what it was
at the call, as a body stores nothing, so a run there reads what a run right
after the call reads. On a path of the body that does not make it, the run of it
is one that the program does not have, which only makes `silent_sound` say
more.

A read in the nested body walks back to where it is made, then to the entry of
the outer body, and from there it goes on as for a closure that escapes in the
function: from each call of the outer body, what reaches the call and what the
stores after it left (`Prog.lateTop`, `Prog.escSiteAt`). That is what the
analyzer does since #473: the walk from the `MakeClosure` is late
(`storeWalk.late`), so the place it records at the entry of the outer body is
late too (`storeCaptured`), and `walkToRuns` adds the stores after each call
(`Guards.lateRuns`). Before the fix, it took the stores before each call only,
and missed a store after it, which `lateRuns_needed` shows. A body stores
nothing, so the walk from where the nested closure is made finds at the entry
of the body what it finds at the top of its own block, and `Prog.lateTop` takes
each body that has that block (`Prog.blocksAfter`).

`EscInv` is why that is sound. Its entry for such a closure starts at the call
(`Prog.escFrom`): there, what the walk of the function finds is `MemInv`
(`EscInv.call`), and from there on each step keeps it as for a closure made in
the function. `RunInv.escRun` turns it into `MemInv` at the entry of the nested
body (`Prog.mem_lateTop`). `nestEscFineWorld_fine` shows that `wf` accepts such
a program, and that `silent_sound` covers it.

`wf` changes in two places. `innerOk` accepts a nested closure that is only
passed on, when each body that has where it is made is only called
(`Prog.madeInCalled`). No proof reads that: the model has no run of one made in
a body that is deferred or escapes, and `madeInCalled` refuses such a program,
which the exporter refuses too. `wfEsc` asks of each call of a body that makes a
nested closure (`Prog.lateSites`) what it asked of each place a closure is
made: the blocks after it are closed under the blocks
they lead to. That holds of every program whose blocks lead only to blocks it
has, since `closeIter` finds those sets in as many rounds as there are blocks.
It excludes nothing, and saves a proof that `closeIter` converges. zlcmodel
checks all of `wf` on every program.
### Each guard of the tracer is needed (`Guards.lean`, `Cycle.lean`)

`Guards` (`Tracer.lean`) names the choices that the tracer makes on a program.
`Guards.real` is the tracer. Each row turns one choice off, and gives a program
that the tracer then gets wrong and the real tracer gets right.

| Wrong | Meaning | How the theorem shows it |
| --- | --- | --- |
| `Unsound` | Silent for a terminator that some path reaches with no context | A run (`Prog.runPicks`) that gives the terminator's event no context |
| `FalseAlarm` | Reports a terminator that has context on every path | The real tracer is silent, and `silent_sound` gives the context |

The mutant seeds the same bug in `internal/chain`. The test beside it must
catch it.

| Guard | Without it | Theorem | Mutant |
| --- | --- | --- | --- |
| A trace in progress is `neutral` (`memo.go:64`) | `no` reports every loop whose sources have context. `yes` accepts a cycle that no source feeds | `inProgress_no_wrong`, `inProgress_yes_wrong` | "a value in progress is a no" |
| A verdict is kept only while its frame is on the stack (`memo.go:69`) | A Phi found `yes` while another was in progress is `yes` again once that one is done, though it is `no` | `keepForever_wrong` | "a verdict kept for a frame is used once the frame is gone" |
| A nil event on a Phi is `neutral` (`tracing.go:233`) | `FalseAlarm` for `var e *Event; if c { e = ….Ctx(ctx) }` | `nilNeutral_needed` | "a nil event on a Phi is a no" |
| A call that returns nil, `Event.Discard`, is a nil event on a Phi (`tracing.go:233`, #406) | A false alarm for `if c { e = ….Discard() } else { e = ….Ctx(ctx) }`, which `TestDiscardAgreesWithLean` finds | (the guard above) | "a call that returns nil is no nil event on a Phi", "the model takes a call that returns nil for no nil event" |
| A nil event that a method is called on, or that is logged, is `yes` (`tracing.go:178`, `tracing.go:198`, #406) | `FalseAlarm` for `….Ctx(ctx).Discard().Msg("x")`, which logs nothing | `nilDirect_needed` | "a nil event that a method is called on is a no", "a call that returns nil, read directly, is a no" |
| Every edge of a Phi must have context (`tracing.go:272`) | `Unsound` for an event with context on one branch only | `phiAll_needed` | "a Phi merges with some", "a Phi drops its first edge, against the oracle" |
| A fresh context is no context (`tracing.go:204`) | `Unsound` for `.Ctx(context.Background())` | `freshNoCtx_needed` | "a fresh context counts as a context", "a fresh context counts as a context, against the oracle" |
| `Logger.Output` keeps only the stored sources (`tracing.go:73`) | `Unsound` for a Logger with `Context.Ctx`, past `Output` | `narrow_needed` | "a chain call keeps every source", "an event is made from a Context, as it is from a Logger", "the trace follows the receiver of a call that returns nil" |
| A source counts only when the state accepts it (`tracing.go:46`) | `Unsound`, the same program | `accepts_needed` | "a source counts in any state", "a source counts when it is any source the state accepts" |
| A call of a func literal is what that call passes (`traceLiteralSource`) | `FalseAlarm` for `id(ctxEvent)` when `id(plain)` is called too | `litArg_needed` | "a func literal call is its returned parameter only" |
| A call of a func literal is not merged with `or` (#441) | The trace closes a cycle through `or` when the func literal is called in a loop, and its answer then depends on where the trace enters it | `alt_cycle_entry_matters`, and `Prog.graph_phiOnly` for the tracer | "a func literal call is its returned parameter, or else the argument" |
| A func literal parameter has context when every call passes it (`tracing.go:445`) | `Unsound` for a terminator on the parameter, when `id(plain)` and `id(ctxEvent)` are called | `argsAll_needed` | "a func literal parameter has context when one call passes it" |
| A store that writes the place on every run ends the walk (`store.go:2400`) | `FalseAlarm` for `h.a = plain; h.a = ctx; h.a.Msg()` | `mustStop_needed` | "a store that writes the place on every run does not end the walk" |
| A store that may write the place does not end it (`store.go:2397`) | `Unsound` for `arr[0] = plain; arr[n] = ctx; arr[0].Msg()`, with `n` 1 | `mayContinues_needed` | "a store that may write the place ends the walk" |
| A store to another field or element is not one of the values (`place.go:200`) | `FalseAlarm` for `h.a = ctx; h.b = plain; h.a.Msg()` | `disjoint_needed` | "a store to another field or element is one of the values the read sees" |
| The walk ends where the variable is made (`store.go:2385`) | `FalseAlarm` for a struct made in a loop, read before the store that follows it | `allocStops_needed` | "the declaration of a variable does not end the walk" |
| What a variable holds before a store is a nil event, `neutral` (`store.go:2385`) | `FalseAlarm` for `var h holder; if c { h.a = ctxEvent }; h.a.Msg()` | `zeroNeutral_needed` | "the zero value of a variable is not a nil event" |
| A path to the entry of the function reads what the caller left, which is a `no` (`store.go:2338`) | `Unsound` for `if c { q.a = ctxEvent }; q.a.Msg()` with `q` a parameter | `entryUnknown_needed` | "a path to the entry of the function carries nothing" |
| Every value that a read sees must have context (`tracing.go:379`) | `Unsound` for a field that holds a ctx event on one branch and a plain one on the other | `storesAll_needed` | "the stores that reach a read merge with some" |
| A nil event that is stored is `neutral` (`tracing.go:397`) | `FalseAlarm` for `if c { h.a = nil } else { h.a = ctxEvent }` | `nilStore_needed` | "a nil event that is stored is a no" |
| An element at a parameter is the same element wherever it is met (`store.go:2640`) | `FalseAlarm` for `arr[1] = plain; arr[n] = ctx; arr[n].Msg()` | `onceSame_needed` | "an index that is a parameter is not one value" |
| An element at a counter of a loop is not one value (`store.go:2640`) | `Unsound` for `arr[0] = plain; arr[i] = ctx; arr[j].Msg()`, with `i` 1 and `j` 0 | `manyNotOnce_needed` | "an index that a loop computes again is one value" |
| A variable that a closure captures holds what reaches its calls (`resolve.go:248`) | `FalseAlarm` for `e = ctxEvent; g := func() { e.Msg("x") }; g()` | `capturedKnown_needed` | "a variable that a closure captures is unknown to it" |
| A closure that is only called reads what reaches each call, not where it is made (`store.go:1932`) | `Unsound` for `e = ctxEvent; g := func() { e.Msg("x") }; e = plain; g()` | `atCalls_needed` | "a closure that is only called reads what reaches where it is made" |
| A closure that is called twice reads what reaches both calls (`store.go:1933`) | `Unsound` for `e = plain; g(); e = ctxEvent; g()` | `allCalls_needed` | "a closure that is called twice reads what reaches the last call only" |
| A closure that is only deferred reads what reaches the returns after the `defer` (`store.go:1928`) | `FalseAlarm` for `e = plain; defer g(); e = ctxEvent` | `deferAtReturns_needed` | "a closure that is only deferred reads what reaches the defer" |
| The walk back from a return keeps to the paths that pass the `defer` (`store.go:1993`) | `FalseAlarm` for `e = plain; if c { defer g(); e = ctxEvent }` | `deferThrough_needed` | "the walk back from a return after a defer takes every path" |
| A closure that escapes reads every store after it is made (`store.go:1856`, `addStoresAfter`) | `Unsound` for `e = ctxEvent; g := func() { e.Msg("x") }; go g(); e = plain` | `storesAfter_needed` | "a closure that escapes reads what reaches where it is made only" |
| The stores after a closure that escapes stop where its variable is made again (`store.go:2811`, `addStoresAfter`) | `FalseAlarm` for `for c { var e; e = plain; e = ctxEvent; go func() { e.Msg("x") }() }` | `loopStops_needed` | "the stores after a closure that escapes go on past where its variable is made again" |
| A deferred closure reads a variable declared in a loop as a closure that escapes does (`store.go:1926`, `walkToRuns`) | `Unsound` for `for { var e; e = plain; defer func() { e.Msg("x") }(); if c { e = ctxEvent; return } }`: the closure deferred on the first run reads its own `e` | `loopDefer_needed` | "a deferred closure reads a variable declared in a loop at the returns" |
| A walk for a nested closure goes on from where the body that calls it runs (`store.go:2325`, `resolve.go:227`) | `FalseAlarm` for `e = ctxEvent; g := func() { h := func() { e.Msg("x") }; h() }; g()` | `nestedRuns_needed` | "a variable that a nested closure captures is unknown to it" |
| The same, for a nested closure that is deferred: the walk back from the returns of the body goes on from where the body runs | `FalseAlarm` for `e = ctxEvent; g := func() { h := func() { e.Msg("x") }; defer h() }; g(); e = plain` | `nestedRuns_deferred_needed` | (the mutant above) |
| A walk for a nested closure that escapes goes on from each call of the body that made it with the stores after the call too (`store.go:1936`, `walkToRuns` with `late`) | `Unsound` for `e = ctxEvent; g := func() { go func() { e.Msg("x") }() }; g(); e = plain` | `lateRuns_needed` | "a closure passed on in a body leaves out the stores after a call of the body", "the entry of a body that a closure passed on there walks to is read as for a call" |

The cycle section's hypothesis, that no `some` is on a cycle, is not a guard
of the tracer. `alt_cycle_entry_matters` shows what it costs when it fails.

`setsCtx` and `receiverState` are functions, not switches. `narrow_needed`
and `accepts_needed` each change one of them in one way. The other mutants
in those rows change them in other ways, and `TestTraceStateAgreesWithLean`
catches each, since it checks both functions on every state and every method.
The case of `receiverState` for a call that returns nil changes no answer in
the model: a call that returns nil is a `yes` before `receiverState` is read
(`nodeOfT`, `tracing.go:198`), and the only such call, `Event.Discard`
(`nil_is_discard`), returns an event. In the Go code it also ends the summary
of a func literal at such a call (`summarizeValue`, `tracing.go:803`), which
the model does not have: it has no func literal that returns more than its
parameter (below).

`proof/guards.sh`, which `verify.sh` runs, fails when a field of `Guards` has
no theorem here, when a `FalseAlarm` world has no theorem that a run gets to
it (`Prog.Defines`, such as `nilWorld_defines`), when a row names a mutant
that `mutants/` does not have, and when a mutant of the tracer is
not named in this file. Its mutants are "a guard has no theorem that it is
needed", "a false alarm has no run that gets to the terminator" and "a guard
has no row in INVARIANTS.md".

### Not modeled

* Pointers that are not a variable or a parameter: a pointer that a Phi picks
  or that is read from memory (`storePointers`, `storesReachingPicked`), a
  global, and aliasing between two pointer parameters. The model gives each
  root its own cells.
* Struct values stored or copied whole (`copied`), composite literals, and
  anything that writes memory but a store: a call, a closure, or a callee
  (#115). A program that has one is refused by the exporter.
* The model has no closure that is called by a variable, that has parameters
  or results, or that writes what it captures (`closureStore_needed`). It has
  a closure passed to a call only for a call that is given closures and
  nothing else. The exporter refuses the rest.
* The model has no nested closure more than one level deep. The exporter
  refuses one.
* The model has a nested closure that escapes only in the body of a closure
  that is only called (`Prog.madeInCalled`). The exporter refuses one in a body
  that is deferred or escapes. The analyzer reads one there as it reads the
  outer closure: the walk from its `defer` or from where it is made, which the
  fixtures `goodNestedGoInDeferredOuter` and `goodNestedGoInEscapingOuter` hold.
  The exporter also refuses a nested closure that is both called and deferred,
  or passed on and run there too.
* The model has no nested closure that captures a variable of the body it is
  in. That is a variable made in a body, which the model does not have. The
  exporter refuses one.
* The model has no func literal that returns more than its parameter. The
  exporter refuses one. So the summary of a func literal (`summarizeLiteral`)
  is in the model only for one that returns its parameter. A chain on it, a
  Phi, a read back from memory, a call of another func literal, and recursion
  are held to the `iife` fixtures and `TestTraceOrderDoesNotMatter`, and to
  the mutants "a func literal's summary takes a call of a func literal for a
  value", "a group of func literals is walked once", "a summary in a group is
  not walked again on the next pass" and "a pointer parameter returned is
  traced through every call". The mutant "a summary in a group is dropped
  before the group is done" holds its work, which grew exponentially in the
  size of the group before #462.
* `Ctx` calls in place, past what the section below covers: an origin in a
  loop, the entry check, memory, closures and func literals next to a `Ctx`
  call. See "Not modeled yet" there.
* Dead-edge pruning (`LiveEdgeValues`) and the frame-scoped memo, which the
  model reads as the trace of `Cycle.lean`, without a memo.
* The guards of what is not modeled here, and of dead-edge pruning, have no
  theorem. Their mutants run against the fixtures or the oracle.

## A silent answer for `Ctx` in place (`InPlace.lean`, `InPlaceGhost.lean`, `InPlaceInv.lean`, `InPlaceSound.lean`, `internal/chain/event.go`)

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
(`Ghost.logged`), whatever its level: zerolog runs the hooks on an event that
`Event.Discard` disabled, and only skips the write (#442).

| Claim | Theorem | Go check |
| --- | --- | --- |
| The ghost agrees with the program: the event a value is is one of its sources, or the value may be nil and is nil. While no fresh `Ctx` call has run on an event, a snapshot with context means the event has it | `GInv`, kept by `GReach.ginv` | |
| A value that a nil check rules nil out for in a block (`Prog.nonNilAt`) is not nil in a run there: the run entered the arm of the check, which dominates the block, and the value was defined before it | `GInv.guard`, with `Prog.nonNilAt_enter` | |
| A fresh `Ctx` call that has run on an event is one the run got to on its way to its point (`Prog.FreshRan`) | `GInv.clean` | |
| A Phi whose edges are all values of one Phi of events (`Prog.rootPhi`) is that Phi's event in every run that defined it: it took an edge, and the root was defined before | `GInv.phiRoot`, with `Prog.defBlk_rootPhi` | |
| At a point that the walk gets to with a value whose event is the origin `a`, `a` has context, or the chain has it and no fresh `Ctx` call has run on `a`, or the path remembers a value whose event is `a` (`Prog.setPast`): a `Ctx` call given the context in scope on it runs later on the path, and gives `a` the context | `FwdInv`, kept by `GReach.fwd` | |
| Each block the walk enters leads to the point it is from | `Prog.Cert.leads`, from `cert_of_walkGood` | |
| `Prog.following` has every block a path enters after a block, in a program with no loop | `Prog.mem_following` | |
| **A silent answer for `Ctx` in place is right**: when `Prog.silentAt` holds for a terminator, every run that gets to it logs an event with context, or a nil event | `inPlace_sound` | `TestCtxInPlaceAgreesWithLean`, both ways |
| The answer at any point is right for the event there, after every call that ran on it before the point | `inPlace_sound_at` | |
| The theorem is about programs that need the walk: one where the trace alone is not silent and the walk is | `inPlace_sound_applies` | |

`inPlace_sound` asks for a program with no loop, each value defined once
(`Prog.wfPlace`), and nothing of the events the receiver can be. The walk asks
what it needs of each `Ctx` call and Phi edge itself. The Program column names
the program that the issue found, in `TestIssuesOnOracle`
(`oracle_issues_test.go`). The test runs each on zerolog, and holds the
analyzer to what the runs log: a report where one lost the context, and silence
where none did. Its mutant is "a Ctx call in place counts on a value that may be
nil, on the programs of the issues".

| What the walk asks | Before | Program | Issue |
| --- | --- | --- | --- |
| A `Ctx` call given the context in scope counts only on the event alone, never nil, or on the Phi the path carries or a value of its chain (`counts`) | `var e *Event; if c { e = o }; e.Ctx(ctx); o.Msg("x")` was silent, and a call on a Phi of two events counted for both | "#416: a Ctx call on a Phi of the event and nil", "#416: a Ctx call on another Phi of the same two events" | #416 |
| A fresh `Ctx` call that can run on the event counts (`ctxCallOn`) | `o.Ctx(ctx); e.Ctx(context.Background()); o.Msg("x")`, with `e` a Phi of `o` and another event, was silent | "#416: a fresh Ctx call on a Phi of two events" | #416 |
| The same holds for a fresh `Ctx` call on another Phi that shares an event with the Phi the path carries: an edge of it, or one that takes it as an edge (`ctxCallOn`). The walk takes such an edge only above the call | `e := f; if b { e = g }; f.Ctx(context.Background()); e.Msg("x")`, with `f` a Phi of two events, was silent before #439, and so was the mirror, with the call on a Phi that takes `e`. The rule for #416 reports both. A fresh call after the terminator still does not count | "#431: a fresh Ctx call on an edge of the Phi", "#438: a fresh Ctx call on a Phi that takes the Phi", "#431: the fresh Ctx call after the terminator", and deferred, "#431: deferred, before the fresh Ctx call", "#438: deferred, before the Phi that takes it" | #431, #438 |
| An edge with context of its own ends a path only when no fresh `Ctx` call can run on the event before the point the walk is from (`isOther`, `freshCanRun`). A call that ran on the run got to the point, through a block the walk entered, so the point can run after it (`Prog.afterPt`) | The walk ended the path at the edge, before the fresh call. Then, from #414 to #446, a fresh call that cannot run before the terminator also made the edge carry the event, and `r.Msg("x"); e.Ctx(context.Background())` was reported | "#414: a fresh Ctx call before an edge with context of its own", "#446: a fresh Ctx call after the terminator" | #414, #446 |
| Only the Phi the path carries decides its edges (`edgeCarries`) | A Phi edge from the iteration before dropped a path that the receiver does not take | "#423: a Phi edge of the iteration before" | #423 |
| A nil check on the receiver of a `Ctx` call rules nil out where its arm dominates the call (`counts`, `Prog.nonNilAt`) | `if e != nil { e.Ctx(ctx); o.Msg("x") }`, with `e` a Phi of `o` and nil, was reported. A check that a path to the call skips still does not count | "#447: a Ctx call under a nil check", "#447: a Ctx call past a nil check" | #447 |
| A `Ctx` call on another Phi with the same root as the Phi the path carries counts (`counts`, `Prog.rootOf`) | `q := p; if d { q = p.Str("k", "v") }; q.Ctx(ctx); p.Msg("x")`, with `p` a Phi of two events, was reported, and so was a call on a chain of `p` taken before a join that `p` then takes a chain of itself at. A Phi with an edge of another event still has no root | "#448: a Ctx call on another Phi of the same event", "#448: a Ctx call on a chain from before the join" | #448 |
| A fresh `Ctx` call is undone by a `Ctx` call given the context in scope on the same value after it on the path, the first such call after it, with nothing between that makes the value again (`ctxCallOn`, `Prog.setPast`, `Block.clearSet`). On every run, the two calls run on the event the value is | `f.Ctx(context.Background()); f.Ctx(ctx); e.Msg("x")`, with `f` a Phi that is an edge of `e` or takes `e` as an edge, was reported, as was the deferred form. A call on another value, before the fresh one, on some paths only, or after the terminator still leaves the fresh call | "#467: a Ctx call undoes the fresh one", and deferred, "#467: deferred, before both calls" | #467 |
| A `Ctx` call on what `Event.Discard` returns counts for no event, the one `Discard` ran on included (`counts`, `returnsSameEvent`) | Before #433, what `Discard` returns was the event it ran on, so `d := e; if c { d = e.Discard() }; d.Ctx(ctx); e.Msg("x")` was silent. `Discard` disables `e`, but `Msg` runs the hooks on it with no context | "#442: a Ctx call on what Discard returns" | #442 |

A run enters the arm of a nil check only when the value it checks is not nil
(`Block.nonNil`, `Block.admits`). That the arm is the block go/ssa builds for
`if e != nil`, or the else arm of `if e == nil`, with the branch as its one
predecessor, is the exporter's to read (`exportNonNilArm`,
`lean_export_test.go`), and the differential test's to hold the analyzer's
reading (`ssaflow.NonNilAt`) to. The analyzer also asks a call that counts by a
nil check to run on the same iteration's event as the terminator
(`eventQuery.onRunOf`). The model makes no event in a loop, so it does not
have that guard, and the `inplace` fixtures check it.

When the Phi the path carries is not its own root, the analyzer also asks
that its block dominate the `Ctx` call (#448). The call's receiver holds the
root as it is at the call, and the Phi holds it as it was where the Phi last
ran. A walk back from a terminator only carries a Phi where it dominates, so
the check matters only for the walk from a `defer`, which the model does not
have: `Prog.silentDeferred` walks back from each return instead. The model
does not have the check. In a loop, the walk from a `defer` can reach a `Ctx`
call on the root after the loop runs the root again with another event,
without running the Phi's block again first. Without the check, that call
counts for the event the deferred Phi still holds
(`badDeferredCtxOnRootRunAgainInLoop`, and a mutant in
`mutants/`). A path that runs the Phi's block again drops the Phi
there (`badDeferredCtxOnChainOfRootOfLaterIteration`). The check costs a false
positive out of a branch (`limitationDeferredCtxOnChainBeforeJoinInBranch`).

No loop (`Prog.wfPlace`) stays a hypothesis: the ghost run enters each block
once, so each value is defined once, and `Prog.following` finds each block a
path enters. `Prog.wfPlace` also asks that a block before another leads to
it, as SSA has it, so that the blocks the walk enters back from the point lead
to it. No program is known that the analyzer
gets wrong for want of it. The analyzer keeps the old count for a call or a
receiver read from memory, which the model has none of: the known limitation
"Events stored back". For a fresh `Ctx` call, a receiver read from memory
counts as one that is not past the store of what it reads, or when the read
sees one Phi stored before it (`carriedByMemory`), and the `freshctx` and
`deferred` fixtures check that.

Each guard of the walk has a mutant. The in-place model has no switch for
each guard, as `Guards` is for the trace, so no theorem runs the walk without
one. The Program column names the program that an issue found, where there is
one, in `TestIssuesOnOracle`. For a guard that makes the walk silent, a program on
which the analyzer without the guard reports and the model is silent is a false
alarm by `inPlace_sound`, and the differential test finds one.

The differential test reaches each guard whose row names no fixtures. The
fixtures reach the rest.

| Guard | Program | Mutant |
| --- | --- | --- |
| Without context in the chain, a path that gets to where the event is made fails the walk (`event.go:670`) | | "a path that gets to where the event is made needs no Ctx call" |
| A fresh `Ctx` call on the event ends the walk (`event.go:663`) | | "a Ctx call given a fresh context in place is passed over", "a fresh Ctx call in place is passed over, against the oracle" |
| With context in the chain, the walk is skipped only when the function has no fresh `Ctx` call (`event.go:267`) | | "a chain that has context keeps it past a fresh Ctx call in place" |
| A nil Phi edge does not carry the event (`edgeCarries`) | | "a nil edge of a Phi carries the event" |
| An edge of another event does not carry it (`isOther`) | | "an edge of another event carries the event" |
| An edge with context of its own does not carry it (`isOther`) | | "an edge with context of its own carries the event" |
| ... unless a fresh `Ctx` call can run on the event (`isOther`, #414) | "#414: a fresh Ctx call before an edge with context of its own" | "an edge with context of its own ends a path before a fresh Ctx call", against the `inplace` fixtures too: the differential test meets it on some seeds only |
| ... before the terminator (`freshCanRun`, #446) | "#446: a fresh Ctx call after the terminator" | "a fresh Ctx call that cannot run before the terminator counts at an edge with context of its own" |
| Only the Phi the path carries decides its edges (`phisOf`, #423) | "#423: a Phi edge of the iteration before" | "a Phi edge counts for every Phi the path can lead back to" |
| A `Ctx` call counts only on one event (`counts`) | "#416: a Ctx call on another Phi of the same two events" | "a Ctx call in place counts for every event it can run on" |
| ... that is never nil (`counts`, #416) | "#416: a Ctx call on a Phi of the event and nil" | "a Ctx call in place counts on a value that may be nil" |
| ... or not nil by a nil check on it (`ssaflow.NonNilAt`, #447) | "#447: a Ctx call under a nil check" | "a nil check on the receiver does not rule nil out", "the model reads no nil check" |
| ... on the value it checks, and its arm where it is not nil (`ssaflow.NonNilAt`) | "#447: a Ctx call past a nil check" | "a nil check of another value rules nil out", "a nil check rules nil out on its nil arm too", against the `inplace` fixtures: the generator puts no `Ctx` call on the nil arm |
| ... on the same iteration's event (`onRunOf`), which the model has no loop origin for | | "a Ctx call that a nil check lets count may hold another run", against the `inplace` fixtures |
| ... or on the Phi the path carries (`onCarriedPhi`) | | "a Ctx call in place on the Phi the path carries does not count" |
| ... or on a value of its chain (`onCarriedPhi`) | | "a Ctx call in place on a chain of the Phi the path carries does not count", against the `inplace` fixtures: the differential test seldom draws the shape |
| ... or on another Phi with the same root (`onCarriedPhi`, `rootOf`, #448) | "#448: a Ctx call on another Phi of the same event", "#448: a Ctx call on a chain from before the join" | "a Ctx call in place on another Phi of the same event does not count" |
| ... on the root only where the Phi's block dominates the call, when the Phi is not its own root (`onCarriedPhi`, #448), which the model leaves out (above) | | "a Ctx call in place on the root counts for a Phi that does not dominate it", against the `inplace` fixtures |
| ... and not on what `Event.Discard` returns, for the event it ran on (`returnsSameEvent`, #442) | "#442: a Ctx call on what Discard returns" | "a Ctx call on what Discard returns counts for the event it ran on", against the `inplace` and `deferred` fixtures |
| A call on a Phi of events counts for none of them, unless read from memory (`byMemory`, #416) | "#416: a Ctx call on another Phi of the same two events" | "a Ctx call in place on a Phi counts for each event the receiver can be" |
| A fresh `Ctx` call that can run on the event counts (`freshOn`, #416), on another Phi that shares the event too (#431, #438) | "#416: a fresh Ctx call on a Phi of two events", "#431: a fresh Ctx call on an edge of the Phi", "#438: a fresh Ctx call on a Phi that takes the Phi" | "a fresh Ctx call in place counts only on the event alone" |
| ... for a receiver read from memory, past the store of what it reads (`carriedByMemory`) | | "a fresh Ctx call keeps to the event alone for a receiver read from memory", against the `freshctx` and `deferred` fixtures |
| ... or through a read of one Phi stored before it (`carriedByMemory`, `phiOf`) | | "a fresh Ctx call does not see a Phi through a read of it", against the `freshctx` and `deferred` fixtures |
| ... unless a `Ctx` call given the context in scope on the same value runs after it (`undoneBy`, #467) | "#467: a Ctx call undoes the fresh one" | "a Ctx call given ctx on the value of a fresh one after it does not undo it" |
| ... and the walk forgets that value where it is made again, as a Phi around a loop holds another event there (`setPast`) | | "the walk back keeps the value of a Ctx call past where it is made again", against the `freshctx` fixtures: the generator seldom draws the two calls around a loop |
| An element read at another index is never the latest run in the same iteration, and can be after the event is made again (#451), which the model has no loop origin for | | "an element read at another index in the same iteration is never the latest run", "an element read at another index can be the latest run after the event is made again", against the `inplace` fixtures, and "an element read at another index in the same iteration is never the latest run, against the oracle" |

`TestCtxInPlaceAgreesWithLean` generates functions with `pgregory.net/rapid`:
events made once, outside loops, held by aliases and chain calls, some
variables nil at first, and `Ctx` calls with their result unused, in branches
and loops, under nil checks, on what `Event.Discard` returns, on another
variable that is the same event, and given a fresh context on another
variable that shares an event (#431, #438). The exporter refuses a function with a `Ctx` call next to anything
the model does not have (`outsideInPlace`), and the test fails on one. Each
guard has a floor: a share of the terminators whose walk meets it
(`Prog.inPlaceMet`). A guard that drops an edge changes the answer only for a
walk that is silent with it, so the nil edge has a floor there too.

### The runs of the model are runs of zerolog

The theorems speak of every run of `Prog.step`, so they say something of a Go
program only when its runs are among those. The walk of the model is held to
the analyzer, and this holds its runs to zerolog.

| Claim | Go check | Mutant |
| --- | --- | --- |
| For each value of the conditions, the run of `Prog.step` and `Prog.gstep` that takes each branch as they say logs at the terminators that zerolog's does, a deferred one at the return included, and with the context at the same ones (`Prog.runAs`, `Main.lean`) | `TestModelRunsAgreeWithZerolog`, on the programs of `TestCtxInPlaceAgreesWithLean` with no loop | "a terminator of the model logs the value it reads, not the state of its event" |

* The test needs the tags `leanmodel` and `oracle` both.
* About a fifth of the terminators (195 of 866) log on no run of either side: the
  event is nil, or no run gets there. For those the test says only that the two
  agree on that. A floor holds the number of those that log.
* The runs of memory, closures and func literals, which `silent_sound` speaks
  of, have no such check. Nor do loops.
* The model is more lenient than zerolog in one place. A `Ctx` call given a
  fresh context leaves the source `stored` (`Entry.results`), so `inPlace_sound`
  takes `e := zerolog.Ctx(ctx).Info(); e.Ctx(context.Background())` for an event
  with context. zerolog logs it without. The analyzer reports it, and
  `TestCtxInPlaceAgreesWithLean` and `TestOracle` hold it to that, but the
  theorem does not. The test counts `stored` only while no fresh call has run
  on the event (`Ghost.logsCtx`).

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
| Checked where it is deferred, the terminator is a false alarm: every return has context | `deferredAtReturns_needed` | "a deferred terminator is checked where it is deferred" (`TestZerolog/deferred`), and "a deferred terminator is checked where it is deferred, against Chain.lean" (`TestCtxInPlaceAgreesWithLean`) |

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

| Guard | Mutant |
| --- | --- |
| The walk from the `defer` carries the receiver, so a fresh `Ctx` call on its Phi counts (`event.go:763`) | "the walk to the returns after a defer drops the receiver" |
| A path that runs the receiver's Phi again with another event goes on without it, as the Phi holds the event of the next iteration there (`event.go:831`) | "the walk to the returns after a defer carries the receiver past its Phi" |
| What the event has at the `defer` is found for each return, as `Prog.silentDeferred` walks back from each: a fresh `Ctx` call counts at an edge with context of its own only when it can run before that return (`eventQuery.loggedAt`, #446) | "a deferred terminator counts every fresh Ctx call at each return" |
| A `Ctx` call given the context in scope after the `defer`, on the value of a fresh one, undoes it at the returns after both ("#467: deferred, before both calls") | "the walk to the returns after a defer does not undo a fresh Ctx call" |
| ... and only a fresh one on that value (#467) | "the walk to the returns after a defer undoes a fresh Ctx call after a Ctx call on another value" |
| ... and the walk back from the `defer` statement starts with the first such call after it (#467) | "the walk back from a defer statement forgets the Ctx call given ctx after it" |
| ... and forgets the value of the fresh call where it is made again, as a Phi around a loop holds another event there | "the walk to the returns after a defer keeps the value of a fresh Ctx call past where it is made again" |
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
`badDeferredMsgFreshCtxAfterLoopPhiFedBack` (#432). The mutant "the walk to
the returns after a defer keeps a Phi no path looks at" holds the work of that
walk, which grew with the cube of the Phis in a loop (#445). It removes no
guard.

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
