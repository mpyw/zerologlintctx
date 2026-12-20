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
