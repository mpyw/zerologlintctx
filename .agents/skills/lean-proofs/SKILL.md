---
name: lean-proofs
description: "Write or change the Lean proofs in zerologlintctx's proof/ directory, or port a Go algorithm to Lean. Read before adding a theorem, changing a definition that Main.lean exposes, reviewing a PR that changes proof/, or answering whether the proofs are enough."
---

# Proofs that carry weight

`proof/verify.sh` checks the mechanics: every file is imported and built, no escape hatch such as `sorry`, `axiom`, or `implemented_by` is used, and every theorem rests on the standard axioms only. This skill covers what no script can judge, which is whether a theorem says anything.

The plan is the roadmap issue, mpyw/zerologlintctx#404. `proof/INVARIANTS.md` lists each claim, and says which check holds it.

| Command | What it does |
| --- | --- |
| `cd proof && lake build` | Builds the proofs and `zlcmodel`, the model as a program |
| `./proof/verify.sh` | Checks that every file is imported and that each guard has its theorem, row and mutant (`guards.sh`), builds, then checks that every theorem uses the standard axioms only. Rerun `./proof/theorems.sh` into `proof/Axioms.lean` below its header when a theorem is added |
| `ZLC_LEAN_MODEL=$PWD/proof/.lake/build/bin/zlcmodel go test -tags leanmodel -count=1 -timeout 30m ./...` | The differential tests. A missing binary fails them |
| `mutpatch` | Seeds each bug in `mutants/`, one at a time, and requires its check to catch it. `mutpatch --run REGEXP` runs only the mutants that match |
| `TestProgramAgreesWithLean` (root package) | Generates programs, reads their SSA into `Prog` (`lean_export_test.go`), and holds the analyzer to `Prog.verdictAt`. A shape that has no floor in `requireProgramFloors` is not tested |
| `TestCtxInPlaceAgreesWithLean` (root package) | Generates functions with `Ctx` calls in place with `pgregory.net/rapid` (`lean_inplace_test.go`), and holds the analyzer to `Prog.silentAt`, or `Prog.silentDeferred` for a deferred terminator. A failing batch shrinks to one small function. Each guard of the walk has a floor |

## Do not hide the risk in a hypothesis

A theorem is only as good as its hypotheses. `Cycle.trace_eq_yes_iff` holds for a graph of sources and `all` merges, which is `PhiOnly`. That is a statement about the Go code: `tracing.go` merges with `some` at two call sites, through `verdict.or`. The theorem does not say that no cycle runs through one, and `Cycle.alt_cycle_entry_matters` shows what goes wrong if one does. The hypothesis is named, its counterexample is a theorem, and `proof/INVARIANTS.md` lists the question as open until a theorem or a test settles it.

It was settled by running a program: a func literal that returns its parameter, called twice, once in a loop, built a cycle through `or` in `traceReturns` (#408), and one returned through a struct built another (#441). The fixes took the `some` off func literal results: each func literal is summed up once, with holes for what a call passes (`summarizeLiteral`), and a theorem now says the model's graph has none: `Prog.graph_phiOnly`. Prefer a theorem that does not need the hypothesis. `Sound.Prov.sound` is one: a trace that is not `no` is a fine value in every run, whatever the merges on a cycle, so a cycle through one of the other `or` calls would cost a false positive and no missed report.

When a hypothesis states something about the Go code, prove it in a theorem of its own, or make sure a differential test covers it, and name the one that does in the doc comment. `TestTraceMemoAgreesWithLean` covers the other half of the cycle claim: that `traceMemo` computes what `Cycle.trace` does.

## Model what the library does in order

A check whose outcome is fixed in advance makes soundness trivial. A chain is a sequence of calls, and each call narrows or sets the sources that count: `State.receiverState` and `setsCtx` model one step, and the tracer's answer is the walk of the steps, not a verdict read off the last call. A theorem that a chain's verdict survives every step is worth more than one that says a terminator is reported.

## Pair a guard with its counterexample

When the tracer has a guard, such as taking a value in progress for `neutral`, also prove that the guard is needed, with a concrete world where the unguarded version is wrong (`Cycle.inProgress_no_wrong`: taking it for `no` reports every loop whose sources all have context; `Cycle.inProgress_yes_wrong`: taking it for `yes` accepts a cycle that no source feeds). Without the counterexample, a reader can't tell whether the guard matters.

The guards of the tracer on a program are the fields of `Guards` (`Tracer.lean`), and `Guards.real` is the tracer. To add a guard, give it a field, read it where `nodeOfT` (or `Prog.effG`, for the walk of memory) makes the choice, and prove a program in `Guards.lean` that the tracer without it gets wrong. `Guards.Unsound` is a silent terminator that a run reaches with no context (`Guards.unsound_of_badRun`, with the run as `Prog.runPicks` picks). `Guards.FalseAlarm` is a reported terminator that has context on every path (`Guards.falseAlarm_of_silent`, from `silent_sound`). That holds of a value no run gets to, so also prove that a run gets to it (`Prog.Defines`, `Prog.defines_of_defRun`, such as `nilWorld_defines`). Then add its row to the guard table of `proof/INVARIANTS.md`, and seed the same bug as a patch in `mutants/`. `proof/guards.sh`, which `verify.sh` runs, fails when one of these is missing, and when a control on the tracer is not named in `proof/INVARIANTS.md`. A guard that the Go code has and no field names is a choice the model does not vary, and `proof/INVARIANTS.md` lists it as not modeled.

## Prove the walk finds what a run left

A load gives the value the last store to its cell left, and the tracer does not run the program: it walks back from the load (`Prog.table`, `Tracer.lean`). The claim that ties the two is an invariant of every run, `MemInv` in `Memory.lean`: for each cell that a load may read, the store that wrote it last is among what the walk finds from where the run is. Each instruction keeps it (`RunInv.step`). A store that the walk takes for one that writes the whole place must write one cell (`Place.cover_must_eq`), and a cell that two places name is never skipped (`Place.cover_ne_none`). Where the walk is told something it cannot check, the program must say it: `Prog.wfMem` refuses a program that stores a struct whole, and the exporter refuses what writes memory but a store.

An exporter that stands for a variable by what is stored in it hides the walk. A Logger variable is a root, a store and a load before each call with a pointer receiver, so that the tracer's walk is what the model's is. When the analyzer treats two kinds of root alike in the model but not in the code, the differential test finds it: a slice from `make` was `root true` with its place in `Prog.made`, because a read that no store reaches was a `no` there and a nil event for a variable. #411 fixed the analyzer, and `Prog.made` went.

## Prove a call returns to where the walk was

A closure is blocks of its own that a call enters and leaves (`Op.callFn`, `St.ret`, `Block.clo`), and the tracer reads a captured variable in its body by walking from each call (`Prog.topOf`, `Guards.capturedKnown`, `atCalls`, `allCalls`). The invariant does not change: `MemAt` is `MemInv` at a point that is not the run's own. `RunInv.call` enters the body with the walk from the call among what the walk finds at its entry, and keeps `MemAt` at the next instruction in the frame. `RunInv.ret` returns to it. A program that the exporter gives must be `wfClo`: no store and no variable made in a body, a closure made in a body only as a nested one (`Prog.innerOk`), and each body is run. A nested closure is made in the body of another, only called or only deferred in that same body, and runs no closure itself. A call of it keeps the place after it in `St.back`, `BackInv` keeps `MemAt` there, and the tracer's walk from its call goes on from the entry of the outer body to where that body runs (`Prog.topOf`, `Guards.nestedRuns`, `Prog.topOf_callIn`). A `defer` of it keeps it in `St.bdefers`, and its body runs at the returns of the outer body, with `St.back` at the return. The tracer reads it by the walk back from those returns, which goes on, at the entry of the outer body, from where that body runs (`Prog.topOne`, `Prog.deferredOut`). `BDeferInv` keeps that walk from the `defer` on, at where the run is in the outer body (`St.bpt`), and `RunInv.popIn` turns it into `MemAt` at the entry of the nested body. A nested closure that is only passed on escapes, in the body of a closure that is only called (`Prog.madeInCalled`): a call of that body from the function counts it as made (`Prog.escMadeIn`, `St.esc`), and `Prog.escRuns` runs it, at any later point of the function. The tracer reads it by the walk for a closure that escapes, from each call of that body (`Prog.lateTop`, `Guards.lateRuns`), and `EscInv` starts its entry at the call (`Prog.escFrom`, `EscInv.call`). A `defer` finds the closure its `mkClosure` made, which `Prog.wfDefer` checks and no proof reads. A closure that is only deferred (`Op.deferFn`) runs at each return, from `St.defers`, and the tracer reads it by the walk back from those returns along the paths through the `defer` (`Prog.deferredOut`, `Guards.deferAtReturns`, `deferThrough`). That walk is not `MemAt`: `DeferInv` keeps it from the `defer` on, and `RunInv.pop` turns it into `MemInv` at the entry of the body. A closure that escapes (`Prog.escaping`) may run at any point after it is made (`Prog.escRuns`), and reads the instances of the variables it captured (`St.esc`, `St.cap`). The tracer reads it by the walk back from the `mkClosure` and every store after it before the variable is made again (`Prog.escOut`, `Guards.storesAfter`, `loopStops`). `EscInv` keeps that walk from the `mkClosure` on, for the captured instances, and `RunInv.escRun` turns it into `MemInv` at the entry of the body. A deferred body runs on the instances its closure captured too (`St.defers`), and the tracer reads a variable declared in a loop there by the same walk (`Prog.inLoop`, `Guards.loopDefer`). For any other variable, `LoopInv` says the captured instance is the latest, which is what `DeferInv` is about. When the exporter cannot give a closure, it refuses it, and `proof/INVARIANTS.md` lists the shape as not modeled.

## When the plain statement is false, find out why

When a theorem as first stated is false, find the counterexample, prove the strongest true statement, and record the counterexample in the doc comment.

- `Verdict.all_congr` first said that `all` answers from which verdicts occur. A `neutral` source is the counterexample: `[neutral]` and `[]` hold different verdicts and the same answer. The true statement does not see `neutral`.
- `zerologapi.go` said that every method of `Event` that returns an event returns the receiver, except `CreateDict`. `Event.Discard` returns `nil` (`event.go:103-109`). The port found it, `knownGaps` in `internal/zerologapi/lean_test.go` held the gap, and #406 closed it: `Classify` now says `KindNil`, and `Zerolog.nil_is_discard` says it is the only one.

## Port the library apart from the analyzer

A theorem compares two definitions: what the analyzer does, and what the library does. Port the second from the library's source, with its `file:line` in each entry. Never define it from the analyzer's tables, its exception rows, or its helpers. A model built from the analyzer agrees with the analyzer by construction, so the comparison proves nothing.

`Zerolog.lean` is read from zerolog v1.35.1 in the module cache. Each entry's effect is what the body does with the `ctx` field, not what the signature says. `Entry.expected` reads the effect, and `Classify` reads the signature and a table of exceptions, so the two can disagree, and `TestLibraryModelAgreesWithLean` finds where. Where `expected` rests on the analyzer's own decision and not on zerolog, as `Entry.Policy` does for `SourceStored`, the definition says so.

The test checks the port against zerolog too: each entry's `file:line` and result type against the loaded package, and each exported method of `Event`, `Context` and `Logger` against the port, so a new method fails the test until its source is read. `internal/zerologapi/testdata/zerolog` pins the version, and Dependabot bumps it.

## Keep one program out of Lean

A theorem that one program is silent or reported, with a run beside it, says what a test says, and the test runs zerolog and not a model of it. Add the program to `TestIssuesOnOracle` (`oracle_issues_test.go`). A program belongs in Lean when it shows that a guard, or a hypothesis of a theorem, is needed.

## Scope each hypothesis to what the call reads

A hypothesis over every value of the world holds for no real program, so the theorem applies to none. State it over what the call reads, then prove a witness: a concrete world that meets the hypotheses, passed through the theorem itself, so that the theorem's conclusion holds for it (`Cycle.loopWorld_yes` goes through `trace_eq_yes_iff`). A separate example that never calls the theorem doesn't show the hypotheses can be met.

A predicate that a generated world must meet is the same risk. Make it decidable, have the generator check each world with it, and prove that the check implies the predicate.

## Say whether a theorem is per call or per chain

The analyzer reports each terminator on its own. "A silent terminator has context on every path" needs no hypothesis about the calls before it: a terminator logs at its own point, and a call that does not return ends the run before it logs (`silent_sound`, `inPlace_sound_at`). A statement about what the whole chain of calls on one event left needs one: each earlier call returns. A deferred terminator is where it matters, since it logs at the return, and a panic runs it earlier. State the per-call theorem without that hypothesis, state the chain theorem with it (`deferred_sound`), and prove a chain where the chain theorem's conclusion is false without it (`deferred_returns_needed`).

## Name a free continuation

When the model takes a parameter that the code doesn't, say that it is free, and name the theorems that fix it. `Cycle.trace` takes `fuel`, and `trace_eq_no_iff` fixes it at the number of nodes. `Verdict.or` models what the Go `or` returns, not that Go skips `next` when `v` is `yes`, and a Go test holds that.

## Make the model's cases match its words

Each doc comment uses the model's own cases. `Effect.returnsSelf` says the body is `return e`, so every entry that carries it must be a method that ends so, and `Zerolog.event_chain_returns_self` is what says which. A case for "not known" must make the analyzer report, or stay silent, as the docs say, and a theorem must say so: `Verdict.reported_iff` says that only `yes` is silent at a terminator, so `neutral` is reported. That is why a nil event that a method is called on is `yes`, not `neutral` (`nilDirect_needed`): a value with no source may be one whose stores the trace does not see.

## Test both sides of every theorem

A soundness theorem rests on two ports. Each port needs a differential test on generated inputs.

| Port | Compared with | Test |
| --- | --- | --- |
| The verdict merge | `verdict.go` | `TestVerdictMergeAgreesWithLean`, `internal/chain/lean_verdict_test.go` |
| The trace without its memo | `traceMemo` | `TestTraceMemoAgreesWithLean`, `internal/chain/lean_memo_test.go` |
| The trace state | `traceState` | `TestTraceStateAgreesWithLean`, `internal/chain/lean_tracing_test.go` |
| zerolog's effect on the context | `zerologapi.Classify`, on every function and method of zerolog | `TestLibraryModelAgreesWithLean`, `internal/zerologapi/lean_test.go` |
| The runs of a program with `Ctx` in place (`Prog.step`, `Prog.gstep`) | zerolog, run on generated programs | `TestModelRunsAgreeWithZerolog`, `model_runs_test.go` (build tags `leanmodel` and `oracle`). Nothing holds the runs of memory and closures to zerolog |
| The walk for `Ctx` in place | `eventCtxSetInPlace` | `TestCtxInPlaceAgreesWithLean`, `lean_inplace_test.go` |
| The answer for a deferred terminator, at the returns | `ctxSetAfterDefer` | `TestCtxInPlaceAgreesWithLean`, `lean_inplace_test.go` |
| The analyzer, `Classify` included | zerolog, run on generated programs | `TestOracle`, `oracle_test.go` (build tag `oracle`). It tests the Go code, not the port: the port is tied to zerolog by reading, by the `file:line` check, and by `TestLibraryModelAgreesWithLean` against `Classify` |

Expose each in `Main.lean`. Add a patch to `mutants/` with a bug that each test must catch. Don't change a ported definition to make a proof easier. Prove a lemma about it instead.

A generator must vary every input the code branches on, and give a floor that fails the test when a shape is never generated: `TestTraceMemoAgreesWithLean` requires cycles, self loops, empty Phis, shared sources, and nodes traced again after their frame was done. Without the floor, a branch no input reaches passes every run.

## What Lean can't reach

Lean proves facts about the model. Whether the model matches the code is settled by the `leanmodel` tests. Whether the library model matches the library is settled, today, by reading its source and checking the citations. Whether the SSA the tracer reads is what Go's builder gives is a stated hypothesis, not a theorem. When someone asks whether the proofs are enough, answer for each link, and say which one covers each claim.
