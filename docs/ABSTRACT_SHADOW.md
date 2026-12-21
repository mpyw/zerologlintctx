# Abstract interpretation shadow measurement (step 3)

The prototype of `docs/REDESIGN.md` runs behind `-abstract`; the
default analyzer is unchanged. This note records the first shadow
diff on the existing fixtures, taken with

```sh
ZLC_ABSTRACT_SHADOW=1 ZLC_ABSTRACT_SHADOW_OUT=/tmp/shadow.txt \
  go test -run TestAbstractShadowDiff -count=1 .
```

`TestAbstractShadowDiff` (in `abstract_test.go`) loads every
`testdata/src/zerolog/*` fixture package, collects the diagnostics
of the current analyzer and of `-abstract`, and diffs them by
`file:line:col: message`. It is env-gated and does not fail on a
difference: a difference is classified, not checked. The existing
fixtures are not rewritten.

## Counts

| | diagnostics |
|---|---:|
| current analyzer | 930 |
| abstract prototype | 1203 |
| new only | 310 |
| old only | 37 |

## Classification

By the fixture function the diagnostic is in (`good` is silent
under the current analyzer, `bad` reports, `limitation` is a known
limitation of the current analyzer):

| direction | in `good` | in `bad` | in `limitation` | in `evil`/`other` |
|---|---:|---:|---:|---:|
| new only | 273 | 11 | 17 | 9 |
| old only | 0 | 16 | 21 | 0 |

Reading of the four classes the task asks for:

- **Issue closes / limitation changes, in the improving
  direction.** The 21 old-only diagnostics in `limitation`
  functions are false positives of the current analyzer that the
  prototype no longer reports: a helper returning an event or
  Logger with ctx, an event or Logger read back from a slice, map
  or channel it was stored in with ctx, `Ctx` in place on a Phi
  with `nil` under a nil check (#447), a fresh `Ctx` that cannot
  reach the Phi edge with ctx (#446), a `Ctx` result unused in a
  closure, `Context.CreateDict` with ctx, and a terminator after
  an unreachable return. The 17 new-only diagnostics in
  `limitation` functions are the mirror image: false negatives
  the current analyzer is known to miss and the prototype
  reports, as `docs/REDESIGN.md` predicts for the havoc and
  weak-update rules.
- **Limitation changes, in the worsening direction (the price of
  the first options).** The 273 new-only diagnostics in `good`
  functions are false positives of the prototype. They are
  concentrated where the first options are coarse: `memory`
  (141), `inplace` (43) and `phi` (42). The dominant shape is a
  store through a pointer parameter or a field of one
  (`*b.p = b.p.With().Ctx(ctx).Logger()` read back through the
  same pointer): with one unknown object per type the store is a
  weak update of the unknown object's cell, so the read joins the
  unknown initial value and reports. This is the measured price
  of "one unknown object per type" plus weak updates; the
  per-parameter unknown objects with may-alias weak writes that
  `docs/REDESIGN.md` names as the refinement are what would buy
  most of it back. The 11 new-only diagnostics in `bad`
  functions are a second diagnostic on a line the current
  analyzer already reports once (the per-call func-literal
  shapes, where the context-insensitive summary joins the call
  with ctx and the call without), and the 9 in `evil`/`other`
  are context-name differences on shadowed or interleaved
  contexts.
- **Prototype bugs (misses).** The 16 old-only diagnostics in
  `bad` functions are shapes the current analyzer reports and
  the prototype is silent on. They are not one bug but the
  symmetric price of the same coarseness, plus three concrete
  gaps:
  - two pointer parameters of one type are the one unknown
    object, so a `Ctx` or a store through one counts for the
    other (`badEventCtxInPlaceOtherHolder` through two holders
    from one helper, `badLoggerPtrFromCallOther`,
    `badEventCtxBackgroundStoredThroughPointer` and its captured
    variant, where the weak store of `context.Background()`
    joins the unknown freshness);
  - a deferred or goroutine call whose receiver is read through
    a field or a pointer parameter changed after registration
    (`badLoggerPointerPickedInFieldDeferredStoredWithoutCtxAfter`,
    `badLoggerStoredThroughFieldAfterDefer`,
    `badGoFuncLiteralPointerParamChangedAfter`,
    `badCapturedPointerParamPickedWithLoggerOfCtxInIIFE`);
  - a method value or expression called in a func literal
    (`badMsgMethodValueFreshCtxInIIFE`,
    `badPrintMethodValueInIIFE`,
    `badMsgMethodExpressionInIIFE`), a slice written by `copy`
    or through a sub-slice and read at a constant index
    (`badSliceCopiedIntoOrWithCtx`,
    `badSliceWrittenThroughSubSliceOrWithCtx`), a func literal
    that is never called (`badFuncLiteralNeverCalled`), and an
    event made under a constant-false branch, which the
    prototype correctly treats as unreachable
    (`badEventMadeUnderFalseConstant`).
- **Unclassified.** None left at the function-shape level: every
  difference above is in a named fixture function whose intent
  (`good`/`bad`/`limitation`/`evil`) classifies it. Within the
  273 `good` false positives the per-shape split between the
  one-unknown-object price, summary joining, and havoc has not
  been measured separately.

No `LIMITATION` fixture or `docs/ARCHITECTURE.md` text was
changed: the prototype is not the default, so the current
analyzer's expectations still stand. The improvements above are
recorded here and in the new fixture
`testdata/src/zerologabstract/issues`, which pins the verdicts
for #431, #438, #441, #442, #446, #447, #448 and #453 under
`-abstract` only.

## Oracle and corpus

The oracle could not be run against the prototype in this
environment: `go test -tags oracle` with `-abstract` set by an
overlay stops at "zerolog is not in the module cache" (the
oracle runs generated programs on the real zerolog from the
module cache, with the network off), so no miss or false-report
rate was measured.

On the corpus, only topaz was run. The current analyzer
reproduces its golden file there (78 diagnostics, cold clone).
The prototype does not finish topaz in this environment: it
first panicked making a cell per element of a huge array type
(fixed by holding an array of more than 1024 elements as one
cell), and then was killed for memory after about 100 seconds,
producing no diagnostics. The state copies in entry joining,
closure-creation snapshots and deferred registrations are the
suspects; bounding them is step-4 work, and the other four
corpus modules were not run. The golden files were not
touched.

## Step 4: unknown object per origin, may-alias weak writes

Step 4 replaces the one unknown object per type with an unknown
object per origin (parameter, free variable, unseen-call result,
materialized cell, retyped value) plus may-alias weak writes, as
pinned in the step-4 decisions of `docs/REDESIGN.md`, and bounds
the state so the corpus finishes. Same measurement, same
classification:

| | step 3 | step 4 |
|---|---:|---:|
| current analyzer | 930 | 930 |
| abstract | 1203 | 1127 |
| new only | 310 | 224 |
| new only in `good` (false positives) | 273 | 188 |
| new only in `bad` | 11 | 10 |
| new only in `limitation` | 17 | 17 |
| new only in `evil`/`other` | 9 | 9 |
| old only | 37 | 27 |
| old only in `bad` (misses) | 16 | 5 |
| old only in `limitation` (improvements) | 21 | 22 |

Counts move by about one diagnostic between runs (map iteration
order reaches the verdict), so single-count differences are not
read as changes.

Of the 16 step-3 misses, 12 are fixed: the per-origin objects and
weak writes close the two-pointer shapes
(`badEventCtxBackgroundStoredThroughPointer` and its captured
variant, `badLoggerPtrFromCallOther`,
`badCapturedPointerParamPickedWithLoggerOfCtxInIIFE`); the
deferred/goroutine receiver is reloaded from its address at the
judgment point (`badLoggerPointerPickedInFieldDeferredStoredWithoutCtxAfter`,
`badLoggerPointerPickedInNestedFieldDeferredStoredWithoutCtxAfter`,
`badLoggerStoredThroughFieldAfterDefer`,
`badGoFuncLiteralPointerParamChangedAfter`); method values and
expressions in a func literal are resolved through their wrapper
(`badMsgMethodValueFreshCtxInIIFE`, `badPrintMethodValueInIIFE`,
`badMsgMethodExpressionInIIFE`); a summary element load joins the
constant-index cells and a sub-slice is a view of its base
(`badSliceCopiedIntoOrWithCtx`,
`badSliceWrittenThroughSubSliceOrWithCtx`); and a never-called
func literal is seeded as an unknown caller would call it
(`badFuncLiteralNeverCalled`).

The remaining old-only `bad` diagnostics are classified, not
fixed:

- `badEventCtxBackgroundThroughFuncLiteralParamInClosure` is a
  context-name difference: the abstract analysis reports the
  same line as `.Ctx(ctx)` where the current analyzer wants
  `.Ctx(*p)`. It is not silent.
- `badEventMadeUnderFalseConstant` is the constant-folding
  decision: the event is made on an edge no run takes.
- `badEventCtxInPlaceOtherHolder` is the zero-value decision:
  both holders hold a nil event, so the abstract verdict is
  silent on a terminator that logs nothing; the current analyzer
  reports because a `Ctx` on one holder does not cover the other.
- `badEventCtxOnPreviousIterationLoadedBefore` is the
  temporal/correlation shape: an event loaded before its holder
  is replaced in a loop is the same abstract loop site as the
  replacement. Closing it needs the correlation domain the
  redesign does not take (#442 S67, #448 second shape).
- `badLoggerPtrCopiedFromStructParamOnBranch` is a price of the
  state bounds below: the weak/entry bounds join the context
  provenance of the stored pointer into the alias read on the
  other branch.

The 188 remaining `good` false positives are concentrated in
`memory` (80), `phi` (51) and `inplace` (29): Phi joins of
provenance, loop previous-iteration shapes, deferred calls in
loops, context-insensitive summaries joining calls with and
without ctx, and the weak layer joining same-type stores into
alias loads. They are the measured price of the domain as
pinned, not one bug; the gate for the default switch (below)
requires each remaining one to be fixed or documented as a
limitation with a fixture.

No `LIMITATION` fixture or `docs/ARCHITECTURE.md` text was
changed in step 4 either. The per-origin shapes are pinned in
`testdata/src/zerologabstract/issues` (`step4SamePointer`,
`step4OtherPointer`, `step4FreshCtxOtherPointer`) under
`-abstract` only.

### Corpus and oracle, step 4

The state bounds of `docs/REDESIGN.md` (entry shallow-graph
copy, weak-layer sharing and caps, cell pruning, dirty-function
reanalysis, havoc over existing cells, object and token caps)
make topaz finish under `-abstract`, where step 3 was killed
for memory. Corpus runs use `GOMAXPROCS=2 GOMEMLIMIT=3GiB` in
this environment; the golden files are untouched and the
current analyzer reproduces them.

| module | current | abstract | current wall / peak RSS | abstract wall / peak RSS |
|---|---:|---:|---|---|
| topaz | 78 | 74 | 14.9s / 2.33GB | 290s / 3.09GB |
| autobrr | 589 | did not finish | 18.4s / 3.03GB | killed with the measurement run |
| cloudflared | 90 | did not finish | 10.2s / 1.73GB | timeout at 1200s |
| fleet-server | 179 | did not finish | 22.0s / 2.91GB | timeout at 1200s |
| reva | 913 | did not finish | 28.1s / 3.15GB | OOM-killed at 414s / 6.08GB |

Only topaz finishes under `-abstract`. The other four modules
are the performance gate of step 5: every package is analyzed
with every function seeded unknown, and the entry-state joins
that follow are what the bounds above only partly contain.

The oracle was run at `ZLC_ORACLE_PROGRAMS=50` (11 shapes x 50
programs; the reduced run fails its floors by construction, so
the rates are read from the log). The current analyzer misses 0
on every shape. The abstract analysis, by overlay, misses 1 in
mixed closures (0.8% of lost terminators) and 0 in the other
shapes measured, with higher false-report rates than the
current analyzer on closures that escape (38.5% of kept) and
mixed closures (54.4%). The gate requires
`ZLC_ORACLE_PROGRAMS=2000` with 0 misses on every shape before
the default switch; that run, and the mixed-closures miss, are
step-5 work.

### Gate for the default switch

Adopted from the review of the prototype: fixture `good` false
positives 0 and `bad` misses 0, or each remaining one
documented as a limitation with a fixture; oracle at
`ZLC_ORACLE_PROGRAMS=2000` with 0 misses on every shape; corpus
all five modules within memory with every diff from the current
analyzer explained; the fixpoint never hits its round cap in
any of these (when it does, every terminator is reported, so a
capped run cannot pass silently); and main is merged into the
branch as it moves.

## Step 5: relevance, demand, must-write facts, and the gate measured

Step 5 removes the order-dependent state bounds of step 4 and
buys the state size back with relevance and demand slicing,
guarded must-write facts, flow-insensitive globals, bounded
materialized origins and accumulating summaries, as pinned in
the step-5 decisions of `docs/REDESIGN.md`. The transfer rules
do not change. Two transfer bugs found while measuring are
fixed with it: a single-value type assertion is the asserted
value itself, not a tuple, so an event boxed in an interface
and asserted back keeps its token; and `transferPoolNew` never
found the `New` field of a `sync.Pool` (the composite check was
negated), so `Get` read only the pool cell, whose zero value is
nil, and a terminator on what `Get` returned was silent however
`New` made it. `Get` now joins what `New` makes, and an unseen
`New` joins unknown. Both shapes are pinned in
`testdata/src/zerologabstract/issues`.

### Shadow, step 5

Same measurement, classified by the fixture function:

| | step 4 | step 5 |
|---|---:|---:|
| current analyzer | 930 | 930 |
| abstract | 1127 | 1091 |
| new only | 224 | 206 |
| new only in `good` (false positives) | 188 | 159 |
| new only in `bad` | 10 | 10 |
| new only in `limitation` | 17 | 17 |
| new only in `evil`/`other` | 9 | 7 |
| old only | 27 | 32 |
| old only in `bad` (misses) | 5 | 4 |
| old only in `limitation` (improvements) | 22 | 27 |
| old only in `evil` | 0 | 1 |

The 10 new-only diagnostics in `bad` functions are a second
diagnostic on a line the current analyzer already reports: the
per-call func-literal shapes, where the context-insensitive
summary joins the call with ctx and the call without, and
`badEventCtxBackgroundThroughFuncLiteralParamInClosure`, where
the abstract analysis reports the same line as `.Ctx(ctx)` and
the current analyzer wants `.Ctx(*p)`. The 7 in `evil`/`other`
are context-name differences on shadowed or interleaved
contexts and terminators in helper functions the current
analyzer reaches under another name. The 17 new-only in
`limitation` functions are known false negatives of the
current analyzer that the abstract analysis reports, and the
27 old-only in `limitation` functions are known false
positives of the current analyzer that it no longer reports,
`limitationSyncPool` among them, silent through the `New`
summary. No `LIMITATION` fixture or
`docs/ARCHITECTURE.md` text was changed: the abstract
analysis is not the default, so the current analyzer's
expectations still stand, and the limitation list is rewritten
only at the swap, for the rows that then remain.

The 4 old-only `bad` diagnostics are the step-4 remainder,
classified, not fixed:

- `badEventCtxBackgroundThroughFuncLiteralParamInClosure` is
  a context-name difference, above. It is not silent.
- `badEventMadeUnderFalseConstant` is the constant-folding
  decision: the event is made on an edge no run takes.
- `badEventCtxInPlaceOtherHolder` is the zero-value decision:
  both holders hold a nil event, so the abstract verdict is
  silent on a terminator that logs nothing.
- `badEventCtxOnPreviousIterationLoadedBefore` is the
  temporal/correlation shape: an event loaded before its
  holder is replaced in a loop is the same abstract loop site
  as the replacement. Closing it needs the correlation domain
  the redesign does not take.

The 159 remaining `good` false positives, by fixture package:
`memory` 69, `phi` 35, `inplace` 28, `iife` 9, `deferred` 8,
`closures` 3, `freshctx` 3, `alias` 2, `methods` 1,
`stores` 1. By shape they are the price of the domain as
pinned, in four groups:

- **Correlation between two values** (the largest group, in
  `memory`, `phi` and `inplace`): a pointer picked between a
  field and a Logger with ctx, a holder kept from a previous
  loop iteration, an element made in a loop and read through
  a box, a variable index read at a constant index. The state
  joins the two choices, so the read may hold the one without
  ctx. This is the disjunctive domain `docs/REDESIGN.md`
  names and does not take.
- **Must-write identity lost through a copy or a closure**
  (`memory`, `inplace`, `iife`): a pointer received, loaded
  or returned, put in a struct field or captured, stored
  through the copy and read through the original; an in-place
  `Ctx` in a nested IIFE on a field of a pointer parameter; a
  global field replaced and read in an IIFE. The guarded fact
  is keyed by the derivation identity, and these derivations
  do not normalize to one identity, so the read sees the may
  state with the initial unknown value joined in.
- **Deferred and goroutine calls in loops** (`deferred`,
  `closures`): a deferred terminator registered in a loop is
  judged at the returns in the joined state of every
  iteration, including the one before the `Ctx` call of its
  own iteration.
- **Shapes the current analyzer takes by heuristic**
  (`alias`, `stores`): an event returned by a func value the
  analysis cannot see, which the current analyzer traces as
  if the first argument were the receiver, and a Logger
  converted through a defined type, whose underlying type in
  the fixture stub is an empty struct, so relevance slicing
  holds no token for it. The redesign takes an unseen call to
  return unknown; adopting the first-argument heuristic would
  be a design change, recorded here rather than taken
  silently.

None of the 159 is documented as a limitation with its own
fixture yet, and the four groups above are a classification,
not the limitation list the gate asks for. That, with the
corpus diffs below and the unfinished proof, is why the gate
is not met and step 6 does not start.

### Corpus, step 5

All five modules finish under `-abstract` in this environment
(`GOMAXPROCS=2 GOMEMLIMIT=3GiB`), where step 4 finished only
topaz. The golden files are untouched and the current
analyzer reproduces them exactly. The fixpoint never hits its
round cap (`capped=false` for every package analyzed). Wall
times are this environment's, with other work running beside
the fleet-server and reva runs, so the ratios are an upper
bound, not a benchmark.

| module | current | abstract | both | abstract only | current only | current wall | abstract wall |
|---|---:|---:|---:|---:|---:|---:|---:|
| autobrr | 589 | 239 | 223 | 16 | 366 | 22.0s | 76.3s |
| cloudflared | 90 | 77 | 51 | 26 | 39 | 15.1s | 18.7s |
| fleet-server | 179 | 130 | 107 | 23 | 72 | 25.2s | 191.7s |
| reva | 913 | 262 | 244 | 18 | 669 | 40.4s | 445.0s |
| topaz | 78 | 73 | 50 | 23 | 28 | 21.4s | 95.8s |

Every diff is a missing-`.Ctx(ctx)` diagnostic on one side
only; no position is reported by both with a different
message. The diffs are not explained line by line, and
sampling them does not support reading either direction as
an improvement: abstract-only sites are mostly field or
global Loggers logged without `Ctx` in a closure or helper
the abstract analysis reaches from a context in scope, or on
a Logger parameter whose provenance is unknown; current-only
sites are mostly the same shape — a field Logger logged
without `Ctx` — where the abstract analysis is silent,
because a summary or a must-write fact from a constructor
store gives the field a provenance with ctx, or because the
function is not reached from a root. Which of those silences
are correct and which are misses has not been established
per site, and at 366 current-only diagnostics on autobrr
and 669 on reva it cannot be waved through: the corpus part of the
gate — every diff explained — is not met. Performance is
the other half: even discounting contention, the abstract
analysis is several times the current analyzer's wall time
on fleet-server, reva and topaz, dominated by state cloning,
joining and garbage collection in the packages with the most
functions, not by any one transfer rule.

### Oracle, step 5

At `ZLC_ORACLE_PROGRAMS=2000` with `ZLC_ORACLE_ABSTRACT=1`,
all 11 shapes pass with 0 misses. False reports remain
higher than the current analyzer's on the closure shapes, as
at step 4: 52.9% of kept terminators on closures that escape
and 56.1% on mixed closures, against 3.7% on Ctx in place
and 6.1% on memory. The oracle part of the gate is met; it measures
misses on generated programs, and does not substitute for
the fixture false positives or the corpus diffs above.

### Gate judgment

Against the gate above: oracle met; round cap never fires;
main has not moved. Not met: 159 fixture `good` false
positives, classified in four groups but not documented as
limitations with fixtures; corpus diffs not explained per
site, with the current-only direction large enough to hide
misses; and the proof, where `Alpha` preservation under
`CStep` and the receiver type discipline remain and
`Soundness` is still a `Prop` definition, not a theorem. The
proof stays in the gate for the reason the pull request
records: it is the local-soundness core, and the differential
test, oracle and corpus measure the Go domain without
substituting for it. Step 6 — the default switch, old code
deletion and the limitation list rewrite — therefore does
not start on this branch yet. What remains, in order: finish
the proof; explain or close the corpus current-only diffs,
starting with autobrr; reduce or document the 159 false
positives group by group, each remaining one as a limitation
with a fixture; and bring the wall time down. The merge to
main is the owner's decision when the branch is
release-ready; until then it accumulates here.

## Corpus diffs explained, and the false positives reduced

The step-5 corpus diffs were mostly misses, and the largest
one was a single transfer bug: an unknown-origin value holds
no nil token, and the nil-check edge took that for "cannot be
nil", so the edge past `if err != nil { return err }` was
unreachable and every log after an error check was silent.
That is the bulk of autobrr's 366 and reva's 669 current-only
diagnostics. Three more miss classes of the same kind were
found by classifying what remained:

- Havoc joined `unknown` provenance into a Logger or Context
  copy, and every unseen call counted every global as reached
  and concurrent, so a Logger with ctx stored in a global
  field and read back reported. A Logger is a value; storing
  a copy does not let unseen code change that copy.
- Must-write facts did not cross a closure boundary: a free
  variable kept its own identity instead of the identity of
  the value it captures, the facts a call could reach did not
  cross into the callee entry, the global-state join into an
  entry cleared them, and an accumulated summary intersected
  its exit facts over rounds, so an early round without a
  callee summary kept every later fact out.
- A method of another package, called through the wrapper the
  SSA builder makes on demand, was taken for a synthetic
  wrapper and applied a summary that is never built: its
  result was bottom, a terminator on an event from
  `zerolog/log` was never judged, and a concrete error
  returned through such a method joined with a nil return to
  nil alone, making the caller's error branch unreachable.
  A function of another package is an unseen call, as the
  redesign pins; a concrete error pointer boxed in `error`
  retypes to an unknown origin.

Each shape is pinned in `testdata/src/zerologabstract/issues`
with a control where one discriminates.

### Shadow

| | step 5 | now |
|---|---:|---:|
| current analyzer | 930 | 930 |
| abstract | 1091 | 1061 |
| new only in `good` (false positives) | 159 | 130 |
| new only in `bad` | 10 | 10 |
| new only in `limitation` | 17 | 17 |
| old only in `bad` (misses) | 4 | 4 |
| old only in `limitation` (improvements) | 27 | 27 |

The 4 old-only `bad` diagnostics are the classified step-5
remainder, unchanged. The 130 `good` false positives, by
fixture package: `memory` 51, `phi` 35, `inplace` 19,
`deferred` 8, `iife` 7, `closures` 3, `freshctx` 3,
`alias` 2, `methods` 1, `stores` 1. They are the limitation
list of the abstract domain as pinned, in eight groups; each
group's fixtures are the `good` functions named, which stay
`good` for the current analyzer, so no `LIMITATION` fixture
changes until the swap:

- **Loop correlation and recency** (41): a holder kept from a
  previous iteration, an element made in a loop and read
  through a box, a field kept with ctx after a store in the
  loop (`goodLoopFieldKeptCtxAfterStore`,
  `goodEventCtxOnPreviousIterationForIt`,
  `goodEventCtxOnSameElementMadeInLoop`). One abstract loop
  site stands for every iteration; closing this is the
  disjunctive or recency domain the redesign does not take.
- **Copy and closure identity** (25): a pointer received,
  loaded or returned, put in a field or captured, stored
  through a copy and read through the original
  (`goodReceivedPointerStoredThroughField`,
  `goodPointerFromStructParamCopiedInClosureStoredThroughCopy`,
  `goodCapturedPtrStoreBeforeCall`). The guarded fact is
  keyed by derivation identity, and these derivations do not
  normalize to one identity.
- **Picked pointers, two-value correlation** (20): a pointer
  picked between a field and a Logger with ctx, on one branch
  or the other (`goodEventFieldThroughPointerPickedFromParamCtxOnBoth`,
  `goodLoggerPointerPickedInFieldStoredThrough`). The state
  joins the two choices, so the read may hold the one
  without ctx.
- **Deferred and goroutine calls in loops** (17): a deferred
  terminator registered in a loop is judged at the returns
  in the joined state of every iteration, including the one
  before the `Ctx` call of its own iteration
  (`goodDeferredClosureInLoop`, `goodGoroutineInLoopZeroThenCtx`).
- **Variable index** (8): an element read at a computed
  index joins the summary cell, whose zero element has no
  ctx, however every constant element carries it
  (`goodVariableIndexConstantIndexOnly`,
  `goodVariableIndexFilledInLoop`).
- **Flow-insensitive globals** (8): a global field replaced
  and read back, where another fixture function writes the
  same global from a goroutine or without ctx, so the global
  is concurrent or its cell joins the plain Logger
  (`goodGlobalFieldReadInIIFE`,
  `goodGlobalFieldStoredOnBothBranches`). In one program
  that writer is real; the fixtures are independent
  scenarios sharing one global.
- **Summary context-insensitivity and freshness joins** (7):
  a func literal returning its parameter in a loop, a
  recursive literal, an in-place `Ctx` on one branch and a
  store with ctx on the other
  (`goodFuncLiteralReturnsParamInLoop`,
  `goodRecursiveFuncLiteralResult`,
  `goodEventCtxInPlaceOrStoredWithCtx`).
- **Current-analyzer heuristics** (4): an event returned by
  a func value the analysis cannot see, which the current
  analyzer traces as if the first argument were the receiver
  (`goodEventThroughFuncValue`, `goodCapturedFuncReplacedByValue`),
  and a Logger converted through a defined type whose
  underlying type in the fixture stub is an empty struct, so
  relevance holds no token for it
  (`goodLoggerThroughDefinedType`; in real zerolog the same
  shape is silent).

### Corpus

Golden untouched, capped=false everywhere,
`GOMAXPROCS=2 GOMEMLIMIT=4GiB`:

| module | current | abstract | abstract only | current only | abstract wall |
|---|---:|---:|---:|---:|---:|
| autobrr | 589 | 748 | 161 | 2 | 302s |
| cloudflared | 90 | 141 | 51 | 0 | 58s |
| fleet-server | 179 | 243 | 64 | 0 | 152s |
| reva | 913 | 970 | 59 | 2 | 656s |
| topaz | 78 | 104 | 26 | 0 | 42s |

Every current-only site is now classified, and none is a
miss. The four that remain are dead error branches the
current analyzer reports: autobrr logs the error of
`processItems` and of `ScheduleJob`, reva the error of its
gateway `CreateHome` and of `initNSRequest`, and each of
those functions returns a nil error on every path, so the
log line is unreachable. In particular reva's 669
current-only sites at step 5 are gone: most log through
`log := appctx.GetLogger(ctx)`, a wrapper in another
package returning `zerolog.Ctx(ctx)`, whose result is an
unknown-origin Logger to the abstract analysis, so it
reports them as the current analyzer does; the silence at
step 5 was the nil-edge and on-demand-method misses above,
not stored provenance recognized through the wrapper.

The 361 abstract-only sites classify as follows. 317 are in
functions without a `context.Context` parameter — autobrr
161 in 80 functions, cloudflared 51 in 32, topaz 26 in 8,
reva 59 in 27, fleet-server 20 — helpers reached from a ctx
root, logging through a field, global or local Logger
without `Ctx`. The current analyzer only checks functions
with ctx in scope; the abstract analysis reports the
terminator in the helper under the caller's ctx name, which
is the interprocedural reach the redesign is for. The other
44, all fleet-server, are in functions with ctx and log
through a Logger derived from `zerolog.Ctx(ctx)` — direct
chains, a local `log := zerolog.Ctx(ctx)` captured by
closures, and `m.log` stored from it in a monitor's `Run`.
Those are false positives: the stored provenance is
contaminated by a join or by havoc through an unseen call
that receives a closure capturing the Logger, so the verdict
no longer proves context. They are the corpus face of the
copy/closure-identity limitation group above.

### Performance

The nil-edge fix makes the code after every error check
reachable, which is most of the corpus, so the abstract
analysis is slower than the step-5 measurement that pruned
it: the wall times above are this environment's
(`GOMAXPROCS=2 GOMEMLIMIT=4GiB`, other work running beside
them), and the ratio to the current analyzer is several
times on the large modules. Three exact-preserving changes
buy some of it back: a must-write identity resolves by its
prefixes instead of scanning every place alias, the
must-write layer is shared between state clones and copied
on write as the weak layer already was, and a join of copies
of one value decides by identity instead of merging its
token set and fields again.

A further round of exact-preserving changes, from profiling
topaz, where state cloning, joining and garbage collection
dominated. The weak layer's writers are copied only when
another layer owns them, and its cell and provenance key
maps copy separately; a summary's must-writes intersect as
bitsets over the write universe instead of repeated map
unions, and the write sets are flat key sets instead of a
map per key; a block's successor states are adopted rather
than cloned and joined again, and values are pruned by
precomputed dead-before and dead-at-entry lists instead of
walking the state's values; the global cells join into a
callee entry once per version of the global state, not on
every round; state equality and a settled summary decide by
subset and identity instead of cloning and joining; a
constant is held by pointer, so a value is smaller to copy;
and a return state shares the must-write layer instead of
copying it. No transfer rule changed: the shadow diff is
byte-identical before and after, and the abstract
diagnostics on every corpus module are identical as sorted
sets.

Measured before and after in one environment
(`GOMAXPROCS=2 GOMEMLIMIT=4GiB`, other work running beside
them, so the absolute times are slower than the table
above and only the pair is comparable):

| module | wall before | wall after | peak RSS before | peak RSS after |
|---|---:|---:|---:|---:|
| autobrr | 509s | 246s | 4041MiB | 3932MiB |
| cloudflared | 45s | 46s | 3824MiB | 3232MiB |
| fleet-server | 243s | 133s | 3965MiB | 3953MiB |
| reva | 1129s | 369s | 4259MiB | 4080MiB |
| topaz | 65s | 32s | 3900MiB | 3959MiB |

The large modules roughly halve or better; cloudflared,
whose time is mostly package loading, is unchanged within
noise. Peak RSS stays at the memory limit on the large
modules: the live states, not the allocation rate, set it.
State cloning, joining and garbage collection still
dominate what remains; bringing the wall time to the
current analyzer's is not done.

### Gate judgment

Against the gate: oracle re-measured after these transfer
changes at `ZLC_ORACLE_PROGRAMS=2000` with the abstract
analysis, all 11 shapes passing with 0 misses; round cap
never fires on the corpus; main has not moved. The corpus diffs are now explained per site, and the
remaining four current-only sites are dead error
branches, not misses. The 130 fixture false positives are
documented above as limitations with their fixtures, not
reduced to zero. Not met: the proof — the Lean branch is
merged here, the holder-based invariant `Inv` and
`Inv.transport` are proved, but `Soundness` is still a
`Prop` definition, not a theorem, and the `CStep`
preservation cases remain — and the wall time, halved on
the large corpus modules by the round above but still
several times the current analyzer's. Step 6 therefore
still does not start. What remains, in order: finish the
proof; bring the wall time down further; and, at the swap,
rewrite the limitation list for the rows that then remain.

## Re-review round (2026-12-21)

The re-review asked for four things on the Go side: the
361 abstract-only corpus sites split into true misses of
the current analyzer and false positives, performance
addressed by bounding live state, fixture false positives
reduced starting from Phi of pointers, and the round cap
made a failure of the fixture and oracle runs plus a Go
property test of transfer monotonicity. This section is
that round; step 6 still does not start.

### Corpus abstract-only sites, classified by hand

Every abstract-only site was read with the origin of the
Logger it logs through traced to its construction or to
the caller that passed it. Three verdicts:

- **false**: the Logger already carries context — built
  from `zerolog.Ctx(ctx)`, from a request logger
  (`hlog.FromRequest`), from `appctx.GetLogger(ctx)`, or
  passed from a caller that built it one of those ways.
  The report is wrong.
- **true**: the Logger carries no context and a request or
  job ctx is in scope at the caller, so adding `.Ctx(ctx)`
  (or threading ctx to the helper) is the intended fix.
  The current analyzer misses it because the helper has
  no ctx parameter.
- **no ctx to carry**: the Logger carries no context, but
  the only ctx reachable is a startup, lifecycle or
  scheduler ctx — background loops, IRC state machines,
  QUIC sessions, constructors, config init. The event
  technically lacks context, but there is no request
  context to propagate, so for a user this is noise to
  suppress, not a fix to make.

| module | abstract only | false | true | no ctx to carry |
|---|---:|---:|---:|---:|
| autobrr | 161 | 0 | 3 | 158 |
| cloudflared | 51 | 0 | 3 | 48 |
| fleet-server | 64 | 64 | 0 | 0 |
| reva | 59 | 22 | 14 | 23 |
| topaz | 26 | 9 | 0 | 17 |
| total | 361 | 95 | 20 | 246 |

fleet-server is all false: the 44 in ctx functions log
through `zerolog.Ctx(ctx)` derivations, and the 20 in
helpers receive that same Logger or an `hlog.FromRequest`
request logger as a parameter (`compareHashAndToken`,
`configChangedServer`, `initRuntime`, the OpAMP helpers).
topaz's 9 false are `Runtime` methods logging through
`Runtime.Logger`, stored in `New` from
`zerolog.Ctx(ctx).With()...Logger()`; its other 17 log
through the plain configured application Logger in the
edge plugin's scheduler and in constructors. reva's 22
false are HTTP error helpers (`HandleErrorStatus`,
`HandleWebdavError`, `logProblems`, …) whose `log`
argument is `appctx.GetLogger(ctx)` at every caller; its
14 true are the embedded transfer driver, the gateway
`proxyTo` and a reconciliation job logging through plain
field Loggers under a job ctx. autobrr's 3 true are the
indexer clients' `Do`, where `c.logger(ctx)` falls back
to the static client Logger when ctx carries none — the
report is correct on that path; the other 158 are IRC,
feed-job, list-processor and scheduler Loggers.
cloudflared's 3 true are the proxy stream and request
error paths; the other 48 are QUIC/session/supervisor
and config-init Loggers.

The judgment this forces: of the 361 sites the switch
would add on the corpus, 20 are true misses of the
current analyzer and 341 are false or noise. The
interprocedural reach is real but small; the dominant
terms are stored provenance the analysis contaminates
(95) and background Loggers with no ctx to carry (246).
A default switch on this evidence hurts. What would
change the balance is reporting scope, not precision
alone: for example reporting a helper terminator only
when a ctx actually flows to the call, or treating a
Logger parameter whose every caller passes a ctx-derived
Logger as carrying context. Neither is implemented here;
both are step-6 decisions, not this round's.

### Fixture false positives: 130 to 113

The Phi-of-pointers group was one bug. A place has two
derivations — `h.p` by field extraction from a loaded
struct, and `*(&h.p)` by loading a field address — and
the must-write identity named them differently, so a
pointer stored through one derivation was invisible to a
read through the other. Identities are now canonical:
an address identity ends in `&`, its load drops the `&`.
A must-write alias now also names the cells of the place
the stored value was read from, and a may-write to any
of those cells drops the alias, so a helper that resets
the source place breaks the alias while a helper that
writes nothing keeps it. Fixture pins cover both, with
controls for the identity canonicalization and for the
alias drop.

A load now records its cell's type, which the
monotonicity property test below found missing: a path
join gave an absent cell an unknown-token initial value
that disagreed with the origin a load materialized, so
load was not monotone in the state.

Shadow after the round: current 930, abstract 1038
(was 1061), new-only limitation 17 and unclassified 129,
old-only limitation 30 and unclassified 8. Good-fixture
false positives are 113, down from 130. Two bad-fixture
sites went silent for a concrete reason, not a miss:
`badFieldPointerResetByCallAfterStoredInField` and
`badGlobalPointerSetByCallAfterStoredInField` call
helpers whose bodies are empty, and the summary now
proves they reset nothing, so the stored pointer keeps
its context. They are counted here as improvements; the
nominal bad-fixture miss count rises by those two, and
the four dead-branch misses from the previous section
are unchanged. The fixture gate (good false positives
zero) is still not met at 113.

### Cap failure and monotonicity

A capped fixpoint now fails the fixture and oracle runs:
with `ZLC_ABSTRACT_REQUIRE_UNCAPPED` set, which the
abstract fixture tests and the oracle set, a capped
analysis is an analyzer error instead of the
report-every-terminator fallback. The corpus runs do not
set it and still show the cap never fires there. A
control pins the gate.

Transfer monotonicity is a Go property test (rapid):
value and state joins are monotone, commutative and
idempotent, `KeepsProv` is monotone over non-empty
provenance, `MustHaveContext` does not rise as provenance
grows, and the weak store, the load and the provenance
write are monotone in the state and in the stored value.
The strong update is excluded, as `docs/REDESIGN.md`
confines the non-monotone part there. The test found the
load cell-type gap above.

### Live state bound

A Phi reads only its operand values from a predecessor
edge, so the fixpoint joins those values per predecessor
position instead of retaining a full state per edge. Live
state per function is the block entry states plus the
Phi operand values, and the block states are dead before
the summary builds the exit state. No transfer rule
changed: the shadow diff is byte-identical and corpus
diagnostics are identical on every measured module.
Paired measurement (`GOMAXPROCS=2 GOMEMLIMIT=4GiB`):
topaz 48.4s/3928MiB to 49.7s/3861MiB, cloudflared
46.1s/3036MiB to 39.5s/2963MiB, fleet-server 160.4s
wall/151.3s cpu/3957MiB to 189.9s wall/130.9s
cpu/3982MiB. CPU falls where it is measured; wall is
noisy at the memory limit and peak RSS stays at the
4GiB cap. The retained entry and summary states across a
package, not the edge states, set the footprint, so the
performance gate is still not met. `fixpoint.go` also
sheds summary construction to `fixpoint_summary.go` in
the same namespace (1,301 to 1,085 lines, pure move).

### Gate judgment after this round

Met: oracle, round cap (now also enforced as a failure
in the fixture and oracle runs). Not met: fixture good
false positives 113, not zero; corpus abstract-only
sites are 20 true against 341 false or noise, so the
switch would add mostly noise; wall time and RSS still
several times and at the cap; the proof, which is the
Lean side's. Step 6 does not start. In order: finish the
proof; decide the reporting scope the corpus numbers
above force; reduce the remaining fixture groups
(memory, phi, inplace); bring live state down at the
package level, not the edge level.

### Where reva's analysis time goes (measured 2026-12-21)

Before the next performance round, the share of reva's
analysis time spent in functions that cannot reach a
zerolog Logger or Event was measured, to order the three
levers the re-review proposed: skip functions that never
touch zerolog, take SSA values out of the per-block state,
and persistent maps for the per-block cells.

Method: temporary instrumentation (not committed) timed
every `analyzeFunction` call and classified each analyzed
function. A function touches zerolog directly when a
parameter, free variable, result, instruction value or
operand has a zerolog type (`zerologapi.TypeOf`), or it
calls a zerolog function (`zerologapi.IsZerologFunc`); a
context parameter alone does not count, since passing ctx
through is exactly the candidate for skipping. Touching
propagates backward over static callees. The run was the
corpus measurement shape (`-abstract ./...` on reva,
`GOMAXPROCS=2 GOMEMLIMIT=4GiB`, 244s wall this run);
packages analyze in parallel and in test variants, so the
per-function times sum to far more than the wall time and
only the shares mean anything.

| class | functions | share of `analyzeFunction` time |
|---|---:|---:|
| touches zerolog directly | 434 | 45.0% |
| only through a static callee | 524 | 24.4% |
| cannot reach zerolog | 2,287 | 30.6% |

So lever 1's ceiling on reva is about a third of the
analysis time, and the sound version is smaller than the
ceiling: the classification above is syntactic reach, and
a function in the last row can still reach a relevant
cell through an unseen call, an interface dispatch or an
escape, which an identity summary must rule out, not
assume. The remaining two thirds is functions that do
touch zerolog, where the per-block state clone and join
cost lives. Order for the next round: levers 2 and 3
first (SSA values out of the per-block state, then
persistent cell maps), lever 1 only with a sound
relevant-cell criterion, and each change shown to
preserve results exactly — shadow diff byte-identical,
corpus diagnostics identical as sorted sets.
