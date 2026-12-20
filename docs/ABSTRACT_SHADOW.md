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
