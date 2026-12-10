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

Open: whether the tracer can build a cycle through one of the five `or` calls
of `tracing.go`. That is a claim about programs, the step 4 of roadmap issue
#404.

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
