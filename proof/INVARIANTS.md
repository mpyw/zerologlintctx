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
| A terminator is reported unless the verdict is `yes`, so `neutral` is reported | `reported_iff` | `TestVerdictMergeAgreesWithLean` (`verdictOf`) |

## A trace in progress is neutral (`ZerologLintCtx/Cycle.lean`, `internal/chain/memo.go`)

| Claim | Theorem | Go check |
| --- | --- | --- |
| In a graph of sources and `all` merges, the trace of a node answers from the sources it can reach, whatever the loops and the order | `trace_eq_yes_iff`, `trace_eq_no_iff`, `trace_eq_neutral_iff` | `TestTraceMemoAgreesWithLean` |
| The answer of a node is the merge of the answers of its edges | `trace_phi_eq` | same |
| Such a world exists, with a loop | `loopWorld_yes` | |
| Taking a trace in progress for `no` is wrong | `inProgress_no_wrong` | |
| Taking a trace in progress for `yes` is wrong | `inProgress_yes_wrong` | |
| The hypothesis is needed: with a `some` on the cycle, the answer depends on the entry point | `alt_cycle_entry_matters` | |

The tracer can build a cycle through `or`: `traceReturns` (`tracing.go:641`)
joins the value a func literal returns with the argument that call passes,
and a loop feeds the call's result back into that argument (#408). The claims
above need every merge on a cycle to be `all`, so they say nothing of that
shape. It is not unsound, only inconsistent: the next section holds for it, and
the answer for a terminator depends on the node the trace enters at, and on
which terminator the checker traced before. That is a false positive in the
analyzer, and `TestOrCycleAgreesWithLean` and `TestTraceOrderMattersToAnalyzer`
hold it down until it is fixed.

## A silent terminator has context on every path (`Sound.lean`, `Value.lean`, `Prog.lean`, `Tracer.lean`, `Adequate.lean`)

A function is a list of blocks with Phis, calls of zerolog and calls of a func
literal that returns its parameter (`Prog`). A run keeps what each instruction
gave. `Tracer.lean` makes the graph that the tracer walks from it, and the
claim is about every run, with any loops.

| Claim | Theorem | Go check |
| --- | --- | --- |
| A run owes the graph one earlier value for each Phi and each `alt`, and a fine one for each source of `yes` or `neutral`. Then a node the trace does not answer `no` for has a fine value in the run. No hypothesis on the merges, so it holds with an `alt` on a cycle | `Prov.sound`, `Prov.sound_top` | |
| A call that sets a context gives a value with it, unless it is given a fresh one (`Entry.results`, read from zerolog's effect, against `Entry.expected`, what the tracer is told) | `entails_source` | `TestLibraryModelAgreesWithLean` ties `expected` to `Classify` |
| A call the tracer follows to its receiver gives a fine value when the receiver's is, for each narrowing | `entails_receiver`, `results_some` | same |
| Every instruction of a run, and every Phi on entering a block, leaves what `Prov` asks | `exec_prov`, `phiEntries_fit`, `call_fits`, `litCall_prov`, `Reach.prov` | |
| **A silent terminator has context on every path**: when the trace of its receiver is `yes`, each value that any run gives it is nil or has a context | `silent_sound` | `TestProgramAgreesWithLean` |

`TestProgramAgreesWithLean` reads the SSA that go/ssa builds of generated
functions into `Prog` and holds the analyzer to `verdictAt`, both ways, on
branches, loops, nil events, Phis, Output narrowing, fresh contexts,
`zerolog.Ctx`, and func literals. With `Event.Ctx` calls it holds one way
only: the trace being `yes` must silence the analyzer, which also looks for a
`Ctx` call that changes the event in place, and may find context that the
trace does not.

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
| A nil event on a Phi is `neutral` (`tracing.go:214`) | `FalseAlarm` for `var e *Event; if c { e = ….Ctx(ctx) }` | `nilNeutral_needed` | "a nil event on a Phi is a no" |
| Every edge of a Phi must have context (`tracing.go:241`) | `Unsound` for an event with context on one branch only | `phiAll_needed` | "a Phi merges with some" |
| A fresh context is no context (`tracing.go:188`) | `Unsound` for `.Ctx(context.Background())` | `freshNoCtx_needed` | "a fresh context counts as a context" |
| `Logger.Output` keeps only the stored sources (`tracing.go:70`) | `Unsound` for a Logger with `Context.Ctx`, past `Output` | `narrow_needed` | "a chain call keeps every source" |
| A source counts only when the state accepts it (`tracing.go:45`) | `Unsound`, the same program | `accepts_needed` | "a source counts in any state" |
| A call of a func literal is what that call passes (`tracing.go:641`) | `FalseAlarm` for `id(ctxEvent)` when `id(plain)` is called too | `litAlt_needed` | "a func literal call is its returned parameter only" |
| A func literal parameter has context when every call passes it (`tracing.go:414`) | `Unsound` for `id(plain)` when `id(ctxEvent)` is called too | `argsAll_needed` | "a func literal parameter has context when one call passes it" |

The cycle section's hypothesis, that no `some` is on a cycle, is not a guard
of the tracer. `alt_cycle_entry_matters` shows what it costs when it fails.

### Not modeled

* Stores and loads through fields, pointers and slices. A Logger variable that
  is stored once, before its uses, is read by the exporter as the value stored,
  and the differential test is what holds that to the tracer.
* Closures that capture variables, and func literals that return more than
  their parameter.
* `Ctx` calls that change an event in place (`event.go`, `eventCtxSetInPlace`).
* Dead-edge pruning (`LiveEdgeValues`) and the frame-scoped memo, which the
  model reads as the trace of `Cycle.lean`, without a memo.
* The guards of what is not modeled here, and of dead-edge pruning (roadmap
  step 5). Each waits for its model.
* The chain statement. It needs a `Ctx` call in place, and the hypothesis that
  each call before it returned.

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
| Every chain method of Event returns the event, but `CreateDict` and `Discard` | `event_chain_returns_self` | `knownGaps` |
| Each entry cites a line of zerolog, and its result type | | the same test, against the loaded package |

`knownGaps` in `internal/zerologapi/lean_test.go` lists where `Classify`
differs from zerolog: `Context.CreateDict`, which carries the context, and
`Event.Discard`, which returns nil. The test fails when a gap closes.
