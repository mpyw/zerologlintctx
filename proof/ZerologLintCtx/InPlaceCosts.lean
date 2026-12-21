import ZerologLintCtx.InPlaceSound
import ZerologLintCtx.Guards

/-!
# The programs that #414, #416, #423, #431, #438, #442, #446, #447, #448 and #467 found

`inPlace_sound` once asked three things of the events the receiver can be,
and each had a program here on which the analyzer was silent, and a run that
gets to the terminator and logs an event with no context. The walk now asks
them of each `Ctx` call and each Phi edge itself, so the theorem asks nothing
of the events. Each program stays as a theorem that the analyzer reports it,
beside the run that shows the report is right. #442 is one more: a rule it
asked about would have made the analyzer silent on it. #431 and #438 are
two more, a fresh call on another Phi that shares the event, which the rule
for #416 already reports. `TestCtxInPlaceAgreesWithLean`
holds the analyzer to `Prog.silentAt`, so the analyzer reports each of these
too.

#446, #447, #448 and #467 are the other way: programs on which the analyzer
reported a terminator that every run logs with context. Each stays as a theorem that the
analyzer is silent, which `inPlace_sound` says is right.

The Go form of each is in the issue it names, and in
`testdata/src/zerolog/inplace`.
-/

namespace ZerologLintCtx

/-- A run of `p` with its ghost, which takes the `i`th way the step can go at
each step. -/
def Prog.grun (p : Prog) : St × Ghost → List Nat → Option (St × Ghost)
  | sg, [] => some sg
  | (s, g), i :: is =>
    match (p.step s)[i]? with
    | some t => p.grun (t, p.gstep s t g) is
    | none => none

theorem Prog.grun_greach {p : Prog} :
    ∀ (picks : List Nat) {s : St} {g : Ghost} {s' : St} {g' : Ghost},
      GReach p s g → p.grun (s, g) picks = some (s', g') → GReach p s' g'
  | [], _, _, _, _, hs, h => by
    simp only [Prog.grun, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hs
  | i :: is, s, g, _, _, hs, h => by
    simp only [Prog.grun] at h
    cases hi : (p.step s)[i]? with
    | none => rw [hi] at h; cases h
    | some t =>
      rw [hi] at h
      exact Prog.grun_greach is (GReach.step hs (List.mem_of_getElem? hi)) h

/-- The run that `picks` takes gets to the terminator `t`, and logs the event
that `r` is with no context. -/
def Prog.badGhostRun (p : Prog) (picks : List Nat) (t r : Nat) : Bool :=
  match p.grun (p.initSt [] [], Ghost.init) picks with
  | some (s, g) => p.pointOf t == some (s.blk, s.idx) && !decide ((g.logged r).ok Sources.all)
  | none => false

theorem Prog.bad_of_badGhostRun {p : Prog} {picks : List Nat} {t r : Nat} (h : p.badGhostRun picks t r = true) :
    ∃ s g, GReach p s g ∧ p.pointOf t = some (s.blk, s.idx) ∧ ¬ (g.logged r).ok Sources.all := by
  unfold Prog.badGhostRun at h
  cases hr : p.grun (p.initSt [] [], Ghost.init) picks with
  | none => rw [hr] at h; cases h
  | some sg =>
    rw [hr] at h
    obtain ⟨s, g⟩ := sg
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_false_iff_not] at h
    exact ⟨s, g, Prog.grun_greach picks (GReach.init [] []) hr, h.1, h.2⟩

/-! ## #416: a `Ctx` call on a Phi -/

/-- A `Ctx` call on a Phi of the event and nil (#416):

```go
var e *zerolog.Event
if c {
    e = logger.Info()
}
e.Ctx(ctx)              // e is nil when c is false: no context for o
o.Msg("x")              // reported
```

Here the event is made before the branch, and the Phi is of it and nil. -/
def nilPhiProg : Prog where
  ops := [.nilConst, opNew, opOn .logger "Info" 1, .phi [2, 0], opOn .event "Ctx" 3, opOn .event "Msg" 2]
  blocks := [blk [] [] [0, 1, 2] [1, 2], blk [0] [] [] [3], blk [0] [] [] [3], blk [1, 2] [3] [4, 5] []]

/-- **A `Ctx` call that may run on nil does not count.** -/
theorem inPlace_ctxOnNil_reported :
    nilPhiProg.wfPlace = true ∧ nilPhiProg.termRecv 5 = some 2 ∧ nilPhiProg.silentAt 5 = false ∧
      ∃ s g, GReach nilPhiProg s g ∧ nilPhiProg.pointOf 5 = some (s.blk, s.idx) ∧
        ¬ (g.logged 2).ok Sources.all :=
  ⟨by decide +kernel, rfl, by decide +kernel,
    Prog.bad_of_badGhostRun (picks := [0, 0, 0, 1, 0, 0]) (by decide +kernel)⟩

/-- A `Ctx` call on a Phi of two events (#416): it counts for each, but on a
run it sets the context of one.

```go
e := logger.Info()
if c {
    e = logger.Warn()
}
e.Ctx(ctx)
f := logger.Info()      // the same two events, on the other paths
if d {
    f = ... Warn
}
f.Msg("x")              // reported
```
-/
def twoPhiProg : Prog where
  ops := [opNew, opOn .logger "Info" 0, opOn .logger "Warn" 0, .phi [1, 2], opOn .event "Ctx" 3, .phi [1, 2],
    opOn .event "Msg" 5]
  blocks := [blk [] [] [0, 1, 2] [1, 2], blk [0] [] [] [3], blk [0] [] [] [3], blk [1, 2] [3] [4] [4, 5],
    blk [3] [] [] [6], blk [3] [] [] [6], blk [4, 5] [5] [6] []]

/-- **A `Ctx` call on a Phi of two events counts for neither.** -/
theorem inPlace_ctxOnTwo_reported :
    twoPhiProg.wfPlace = true ∧ twoPhiProg.termRecv 6 = some 5 ∧ twoPhiProg.silentAt 6 = false ∧
      ∃ s g, GReach twoPhiProg s g ∧ twoPhiProg.pointOf 6 = some (s.blk, s.idx) ∧
        ¬ (g.logged 5).ok Sources.all :=
  ⟨by decide +kernel, rfl, by decide +kernel,
    Prog.bad_of_badGhostRun (picks := [0, 0, 0, 0, 0, 0, 1, 0]) (by decide +kernel)⟩

/-- A `Ctx` call given a fresh context on a Phi of two events (the mirror of
#416): the walk passes it over, but on a run it replaces the context of the
event.

```go
o := logger.Info()
e := o
if c {
    e = logger.Warn()
}
o.Ctx(ctx)
e.Ctx(context.Background())   // replaces the context of o when c is false
o.Msg("x")                    // reported
```
-/
def freshPhiProg : Prog where
  ops := [opNew, opOn .logger "Info" 0, opOn .logger "Warn" 0, .phi [1, 2], opOn .event "Ctx" 1,
    opOn .event "Ctx" 3 true, opOn .event "Msg" 1]
  blocks := [blk [] [] [0, 1, 2] [1, 2], blk [0] [] [] [3], blk [0] [] [] [3], blk [1, 2] [3] [4, 5, 6] []]

/-- **A fresh `Ctx` call on a Phi of two events replaces the context of
either.** -/
theorem inPlace_freshOnTwo_reported :
    freshPhiProg.wfPlace = true ∧ freshPhiProg.termRecv 6 = some 1 ∧ freshPhiProg.silentAt 6 = false ∧
      ∃ s g, GReach freshPhiProg s g ∧ freshPhiProg.pointOf 6 = some (s.blk, s.idx) ∧
        ¬ (g.logged 1).ok Sources.all :=
  ⟨by decide +kernel, rfl, by decide +kernel,
    Prog.bad_of_badGhostRun (picks := [0, 0, 0, 0, 0, 0, 0]) (by decide +kernel)⟩

/-! ## #414: a Phi edge with context, and a fresh `Ctx` call -/

/-- A Phi edge with context of its own, and a fresh `Ctx` call on the event
on that path (#414): the walk ends the path at the edge, before the call.

```go
o := logger.Info()
if c {
    o.Ctx(ctx)
    e := o.Ctx(ctx)              // e has context in its chain
    e.Ctx(context.Background())  // replaces the context of o
    h = e
} else {
    o.Ctx(ctx)
    h = o
}
h.Msg("x")                       // reported
```
-/
def freshEdgeProg : Prog where
  ops := [opNew, opOn .logger "Info" 0, opOn .event "Ctx" 1, opOn .event "Ctx" 2 true, opOn .event "Ctx" 1,
    .phi [2, 1], opOn .event "Msg" 5]
  blocks := [blk [] [] [0, 1] [1, 2], blk [0] [] [2, 3] [3], blk [0] [] [4] [3], blk [1, 2] [5] [6] []]

/-- **An edge with context of its own needs no `Ctx` call only when no fresh
one can run on the event.** -/
theorem inPlace_freshEdge_reported :
    freshEdgeProg.wfPlace = true ∧ freshEdgeProg.termRecv 6 = some 5 ∧ freshEdgeProg.silentAt 6 = false ∧
      ∃ s g, GReach freshEdgeProg s g ∧ freshEdgeProg.pointOf 6 = some (s.blk, s.idx) ∧
        ¬ (g.logged 5).ok Sources.all :=
  ⟨by decide +kernel, rfl, by decide +kernel,
    Prog.bad_of_badGhostRun (picks := [0, 0, 0, 0, 0, 0]) (by decide +kernel)⟩

/-! ## #446: a fresh `Ctx` call that cannot run before the terminator -/

/-- An edge with context of its own, and a fresh `Ctx` call on the event after
the terminator (#446):

```go
e := zerolog.Ctx(ctx).Info()    // e has context in its chain
w := logger.Warn()
r := e
if c {
    w.Ctx(ctx)
    r = w
}
r.Msg("x")                      // silent: each run logs an event with context
e.Ctx(context.Background())     // after the terminator
```
-/
def freshAfterProg : Prog where
  ops := [.call (ix .none "Ctx") none false, opOn .logger "Info" 0, opNew, opOn .logger "Warn" 2,
    opOn .event "Ctx" 3, .phi [1, 3], opOn .event "Msg" 5, opOn .event "Ctx" 1 true]
  blocks := [blk [] [] [0, 1, 2, 3] [1, 2], blk [0] [] [4] [2], blk [0, 1] [5] [6, 7] []]

/-- **A fresh `Ctx` call counts at an edge with context of its own only when it
can run before the terminator.** The analyzer is silent, and `inPlace_sound`
says each run that gets to the terminator logs an event with context. The walk
that counts every fresh call of the program, as it did before #446, ends not
good for the origin `e`. -/
theorem inPlace_freshAfter_silent :
    freshAfterProg.wfPlace = true ∧ freshAfterProg.termRecv 6 = some 5 ∧ freshAfterProg.silentAt 6 = true ∧
      (∀ s g, GReach freshAfterProg s g → freshAfterProg.pointOf 6 = some (s.blk, s.idx) →
        (g.logged 5).ok Sources.all) ∧
      freshAfterProg.walkGood ⟨5, 1, freshAfterProg.verdictAt 5 == .yes, freshAfterProg.hasCtxTable, true⟩ 2 0 =
        false := by
  have hwf : freshAfterProg.wfPlace = true := by decide +kernel
  have hs : freshAfterProg.silentAt 6 = true := by decide +kernel
  exact ⟨hwf, rfl, hs, inPlace_sound _ hwf rfl hs, by decide +kernel⟩

/-! ## #447: a nil check -/

/-- A `Ctx` call on a Phi of the event and nil, under a nil check on it
(#447):

```go
var e *zerolog.Event
if c {
    e = o
}
if e != nil {
    e.Ctx(ctx)          // e is o here
    o.Msg("x")          // silent
}
```

The block of the call is the arm of the check (`Block.nonNil`), so a run
enters it only with `e` not nil. `nilCheckProg false` is the same program with
no check: the block is entered either way. -/
def nilCheckProg (check : Bool) : Prog where
  ops := [.nilConst, opNew, opOn .logger "Info" 1, .phi [2, 0], opOn .event "Ctx" 3, opOn .event "Msg" 2]
  blocks := [blk [] [] [0, 1, 2] [1, 2], blk [0] [] [] [3], blk [0] [] [] [3], blk [1, 2] [3] [] [4, 5],
    { blk [3] [] [4, 5] [] with nonNil := if check then some 3 else none }, blk [3] [] [] []]

/-- **A nil check on the receiver rules nil out where it dominates the call.**
The analyzer is silent, and `inPlace_sound` says each run that gets to the
terminator logs an event with context. With no check, the analyzer reports
it, and a run that takes the nil edge logs the event with no context. -/
theorem inPlace_nilCheck_silent :
    (nilCheckProg true).wfPlace = true ∧ (nilCheckProg true).termRecv 5 = some 2 ∧
      (nilCheckProg true).silentAt 5 = true ∧
      (∀ s g, GReach (nilCheckProg true) s g → (nilCheckProg true).pointOf 5 = some (s.blk, s.idx) →
        (g.logged 2).ok Sources.all) ∧
      (nilCheckProg false).silentAt 5 = false ∧
      ∃ s g, GReach (nilCheckProg false) s g ∧ (nilCheckProg false).pointOf 5 = some (s.blk, s.idx) ∧
        ¬ (g.logged 2).ok Sources.all := by
  have hwf : (nilCheckProg true).wfPlace = true := by decide +kernel
  have hs : (nilCheckProg true).silentAt 5 = true := by decide +kernel
  exact ⟨hwf, rfl, hs, inPlace_sound _ hwf rfl hs, by decide +kernel,
    Prog.bad_of_badGhostRun (picks := [0, 0, 0, 1, 0, 0, 0]) (by decide +kernel)⟩

/-- A `Ctx` call on a Phi of the event and nil, past a nil check on it:

```go
var e *zerolog.Event
if c {
    e = o
}
if e != nil {
    e.Str("k", "v")
}
e.Ctx(ctx)              // nil when c is false
o.Msg("x")              // reported
```

The arm of the check is a block on one path to the call, not on every one. -/
def pastNilCheckProg : Prog where
  ops := [.nilConst, opNew, opOn .logger "Info" 1, .phi [2, 0], opOn .event "Ctx" 3, opOn .event "Msg" 2]
  blocks := [blk [] [] [0, 1, 2] [1, 2], blk [0] [] [] [3], blk [0] [] [] [3], blk [1, 2] [3] [] [4, 5],
    { blk [3] [] [] [5] with nonNil := some 3 }, blk [3, 4] [] [4, 5] []]

/-- **A nil check that a path to the call skips does not count.** A run that
takes the nil edge skips the arm, and logs the event with no context. -/
theorem inPlace_pastNilCheck_reported :
    pastNilCheckProg.wfPlace = true ∧ pastNilCheckProg.termRecv 5 = some 2 ∧
      pastNilCheckProg.silentAt 5 = false ∧
      ∃ s g, GReach pastNilCheckProg s g ∧ pastNilCheckProg.pointOf 5 = some (s.blk, s.idx) ∧
        ¬ (g.logged 2).ok Sources.all :=
  ⟨by decide +kernel, rfl, by decide +kernel,
    Prog.bad_of_badGhostRun (picks := [0, 0, 0, 1, 0, 0, 0]) (by decide +kernel)⟩

/-! ## #423: a loop -/

/-- A loop, where a Phi edge of an iteration before is another value (#423):

```go
o := logger.Info()
e := o
for c {
    var g *zerolog.Event
    if d {
        o.Ctx(ctx)
        g = e
    }
    e.Msg("x")          // reported: no context on the first iteration when d is false
    e = g
}
```
-/
def loopProg : Prog where
  ops := [.nilConst, opNew, opOn .logger "Info" 1, .phi [2, 5], opOn .event "Ctx" 2, .phi [3, 0],
    opOn .event "Msg" 3]
  blocks := [blk [] [] [0, 1, 2] [1], blk [0, 4] [3] [] [2, 5], blk [1] [] [] [3, 4], blk [2] [] [4] [4],
    blk [3, 2] [5] [6] [1], blk [1] [] [] []]

/-- **The walk keeps a path around a loop.** The edge of a Phi that the
receiver leads back to through the loop header is not one the path takes. -/
theorem inPlace_loop_reported :
    loopProg.wf = true ∧ loopProg.termRecv 6 = some 3 ∧ loopProg.silentAt 6 = false ∧
      ∃ s g, GReach loopProg s g ∧ loopProg.pointOf 6 = some (s.blk, s.idx) ∧
        ¬ (g.logged 3).ok Sources.all :=
  ⟨by decide +kernel, rfl, by decide +kernel,
    Prog.bad_of_badGhostRun (picks := [0, 0, 0, 0, 0, 1]) (by decide +kernel)⟩

/-! ## #431 and #438: a fresh `Ctx` call on another Phi that shares the event -/

/-- A fresh `Ctx` call on a Phi that is an edge of the logged Phi (#431), or,
with `takes`, on a Phi that takes the logged Phi as an edge (#438):

```go
f := logger.Info().Ctx(ctx)
if a {
    f = logger.Warn().Ctx(ctx)
}
e := logger.Error().Ctx(ctx)
if b {
    e = f
}
f.Ctx(context.Background()) // takes: e is Info or Warn, f takes e when b
e.Msg("x")                  // reported: with b, e is the event f is
```

The walk carries `e`, whose edge `f` it takes only above the call, so the call
is on another Phi than the one it carries. The call can run on an event `e`
can be, and so replaces its context on a run where the two are one event. -/
def freshOtherPhiProg (takes : Bool) : Prog where
  ops := [opNew, opOn .logger "Info" 0, opOn .event "Ctx" 1, opOn .logger "Warn" 0, opOn .event "Ctx" 3,
    .phi [2, 4], opOn .logger "Error" 0, opOn .event "Ctx" 6, .phi [7, 5],
    opOn .event "Ctx" (if takes then 8 else 5) true, opOn .event "Msg" (if takes then 5 else 8)]
  blocks := [blk [] [] [0, 1, 2] [1, 2], blk [0] [] [3, 4] [2], blk [0, 1] [5] [6, 7] [3, 4],
    blk [2] [] [] [4], blk [2, 3] [8] [9, 10] []]

/-- **A fresh `Ctx` call on an edge of the logged Phi replaces its context
(#431).** -/
theorem inPlace_freshOnEdgePhi_reported :
    (freshOtherPhiProg false).wfPlace = true ∧ (freshOtherPhiProg false).termRecv 10 = some 8 ∧
      (freshOtherPhiProg false).silentAt 10 = false ∧
      ∃ s g, GReach (freshOtherPhiProg false) s g ∧ (freshOtherPhiProg false).pointOf 10 = some (s.blk, s.idx) ∧
        ¬ (g.logged 8).ok Sources.all :=
  ⟨by decide +kernel, rfl, by decide +kernel,
    Prog.bad_of_badGhostRun (picks := [0, 0, 0, 1, 0, 0, 0, 0, 0]) (by decide +kernel)⟩

/-- **A fresh `Ctx` call on a Phi that takes the logged Phi as an edge replaces
its context (#438).** -/
theorem inPlace_freshOnTakingPhi_reported :
    (freshOtherPhiProg true).wfPlace = true ∧ (freshOtherPhiProg true).termRecv 10 = some 5 ∧
      (freshOtherPhiProg true).silentAt 10 = false ∧
      ∃ s g, GReach (freshOtherPhiProg true) s g ∧ (freshOtherPhiProg true).pointOf 10 = some (s.blk, s.idx) ∧
        ¬ (g.logged 5).ok Sources.all :=
  ⟨by decide +kernel, rfl, by decide +kernel,
    Prog.bad_of_badGhostRun (picks := [0, 0, 0, 1, 0, 0, 0, 0, 0]) (by decide +kernel)⟩

/-- The program of #431 with the fresh call after the terminator:

```go
e.Msg("x")                  // silent
f.Ctx(context.Background())
```
-/
def freshOtherPhiAfterProg : Prog where
  ops := [opNew, opOn .logger "Info" 0, opOn .event "Ctx" 1, opOn .logger "Warn" 0, opOn .event "Ctx" 3,
    .phi [2, 4], opOn .logger "Error" 0, opOn .event "Ctx" 6, .phi [7, 5], opOn .event "Msg" 8,
    opOn .event "Ctx" 5 true]
  blocks := [blk [] [] [0, 1, 2] [1, 2], blk [0] [] [3, 4] [2], blk [0, 1] [5] [6, 7] [3, 4],
    blk [2] [] [] [4], blk [2, 3] [8] [9, 10] []]

/-- **A fresh `Ctx` call on an edge of the logged Phi after the terminator
does not count.** The analyzer is silent, and `inPlace_sound` says each run
that gets to the terminator logs an event with context. -/
theorem inPlace_freshOnEdgePhiAfter_silent :
    freshOtherPhiAfterProg.wfPlace = true ∧ freshOtherPhiAfterProg.termRecv 9 = some 8 ∧
      freshOtherPhiAfterProg.silentAt 9 = true ∧
      ∀ s g, GReach freshOtherPhiAfterProg s g → freshOtherPhiAfterProg.pointOf 9 = some (s.blk, s.idx) →
        (g.logged 8).ok Sources.all := by
  have hwf : freshOtherPhiAfterProg.wfPlace = true := by decide +kernel
  have hs : freshOtherPhiAfterProg.silentAt 9 = true := by decide +kernel
  exact ⟨hwf, rfl, hs, inPlace_sound _ hwf rfl hs⟩

/-! ## #467: a `Ctx` call on the same value undoes a fresh one -/

/-- The program of #431 with a `Ctx` call given the context in scope on `f`
after the fresh one, or, with `setFirst`, before it:

```go
f := logger.Info().Ctx(ctx)
if a {
    f = logger.Warn().Ctx(ctx)
}
e := logger.Error().Ctx(ctx)
if b {
    e = f
}
f.Ctx(context.Background()) // setFirst: f.Ctx(ctx)
f.Ctx(ctx)                  // setFirst: f.Ctx(context.Background())
e.Msg("x")                  // silent; setFirst: reported
```

The call given `ctx` counts for no event `e` can be: `f` can be two events,
and is not the Phi the walk carries. It runs on the event `f` is, as the fresh
call does, so it gives that event back the context. -/
def undoFreshProg (setFirst : Bool) : Prog where
  ops := [opNew, opOn .logger "Info" 0, opOn .event "Ctx" 1, opOn .logger "Warn" 0, opOn .event "Ctx" 3,
    .phi [2, 4], opOn .logger "Error" 0, opOn .event "Ctx" 6, .phi [7, 5],
    opOn .event "Ctx" 5 !setFirst, opOn .event "Ctx" 5 setFirst, opOn .event "Msg" 8]
  blocks := [blk [] [] [0, 1, 2] [1, 2], blk [0] [] [3, 4] [2], blk [0, 1] [5] [6, 7] [3, 4],
    blk [2] [] [] [4], blk [2, 3] [8] [9, 10, 11] []]

/-- **A `Ctx` call given the context in scope on the value of a fresh one
before it undoes it (#467).** The analyzer is silent, and `inPlace_sound` says
each run that gets to the terminator logs an event with context. With the two
calls the other way, the analyzer reports it, and a run where `e` is the event
`f` is logs it with no context. -/
theorem inPlace_undoFresh_silent :
    (undoFreshProg false).wfPlace = true ∧ (undoFreshProg false).termRecv 11 = some 8 ∧
      (undoFreshProg false).silentAt 11 = true ∧
      (∀ s g, GReach (undoFreshProg false) s g → (undoFreshProg false).pointOf 11 = some (s.blk, s.idx) →
        (g.logged 8).ok Sources.all) ∧
      (undoFreshProg true).silentAt 11 = false ∧
      ∃ s g, GReach (undoFreshProg true) s g ∧ (undoFreshProg true).pointOf 11 = some (s.blk, s.idx) ∧
        ¬ (g.logged 8).ok Sources.all := by
  have hwf : (undoFreshProg false).wfPlace = true := by decide +kernel
  have hs : (undoFreshProg false).silentAt 11 = true := by decide +kernel
  exact ⟨hwf, rfl, hs, inPlace_sound _ hwf rfl hs, by decide +kernel,
    Prog.bad_of_badGhostRun (picks := [0, 0, 0, 1, 0, 0, 0, 0, 0, 0]) (by decide +kernel)⟩

/-! ## #442: a `Ctx` call on what `Event.Discard` returns -/

/-- A `Ctx` call on a Phi of the event and `Event.Discard` on it (#442):

```go
e := logger.Info()
d := e
if c {
    d = e.Discard()     // nil, and e disabled
}
d.Ctx(ctx)              // runs on nil when c is true
e.Msg("x")              // reported
```

`Discard` sets the level of `e` to `Disabled` and returns nil (zerolog
`event.go:103-109`), so the `Ctx` call runs on nil, as for the nil constant.
`Msg` on a disabled event writes nothing (`event.go:85`), but `msg` runs the
hooks of the Logger first (`event.go:150-153`), and a hook reads the context
of the event, which has none. So the ghost logs the state of `e` whatever its
level (`Ghost.logged`), and the analyzer is right to report it. A rule that
counted the call for `e` because `Discard` disabled it would make this program
silent, and the hook would run with no context. -/
def discardOwnProg : Prog where
  ops := [opNew, opOn .logger "Info" 0, opOn .event "Discard" 1, .phi [1, 2], opOn .event "Ctx" 3,
    opOn .event "Msg" 1]
  blocks := [blk [] [] [0, 1] [1, 2], blk [0] [] [] [3], blk [0] [] [2] [3], blk [1, 2] [3] [4, 5] []]

/-- **A `Ctx` call on what `Discard` returns does not count, even for the
event `Discard` ran on.** -/
theorem inPlace_ctxOnOwnDiscard_reported :
    discardOwnProg.wfPlace = true ∧ discardOwnProg.termRecv 5 = some 1 ∧ discardOwnProg.silentAt 5 = false ∧
      ∃ s g, GReach discardOwnProg s g ∧ discardOwnProg.pointOf 5 = some (s.blk, s.idx) ∧
        ¬ (g.logged 1).ok Sources.all :=
  ⟨by decide +kernel, rfl, by decide +kernel,
    Prog.bad_of_badGhostRun (picks := [0, 0, 1, 0, 0, 0]) (by decide +kernel)⟩

/-! ## #448: a `Ctx` call on another Phi of the same event -/

/-- A `Ctx` call on a Phi whose edges are the logged Phi and a chain of it,
or, with `other`, the logged Phi and another event:

```go
p := logger.Info()
if c {
    p = logger.Warn()
}
q := p
if d {
    q = p.Str("k", "v") // other: q = logger.Debug()
}
q.Ctx(ctx)
p.Msg("x")              // silent; other: reported
```
-/
def samePhiProg (other : Bool) : Prog where
  ops := [opNew, opOn .logger "Info" 0, opOn .logger "Warn" 0, .phi [1, 2],
    if other then opOn .logger "Debug" 0 else opOn .event "Str" 3, .phi [3, 4], opOn .event "Ctx" 5,
    opOn .event "Msg" 3]
  blocks := [blk [] [] [0, 1, 2] [1, 2], blk [0] [] [] [3], blk [0] [] [] [3], blk [1, 2] [3] [] [4, 5],
    blk [3] [] [4] [5], blk [3, 4] [5] [6, 7] []]

/-- **A `Ctx` call on a Phi with the same root counts.** The analyzer is
silent, and `inPlace_sound` says each run that gets to the terminator logs an
event with context. When an edge is another event, the analyzer reports it,
and a run that takes that edge logs the event with no context. -/
theorem inPlace_samePhi_silent :
    (samePhiProg false).wfPlace = true ∧ (samePhiProg false).termRecv 7 = some 3 ∧
      (samePhiProg false).silentAt 7 = true ∧
      (∀ s g, GReach (samePhiProg false) s g → (samePhiProg false).pointOf 7 = some (s.blk, s.idx) →
        (g.logged 3).ok Sources.all) ∧
      (samePhiProg true).silentAt 7 = false ∧
      ∃ s g, GReach (samePhiProg true) s g ∧ (samePhiProg true).pointOf 7 = some (s.blk, s.idx) ∧
        ¬ (g.logged 3).ok Sources.all := by
  have hwf : (samePhiProg false).wfPlace = true := by decide +kernel
  have hs : (samePhiProg false).silentAt 7 = true := by decide +kernel
  exact ⟨hwf, rfl, hs, inPlace_sound _ hwf rfl hs, by decide +kernel,
    Prog.bad_of_badGhostRun (picks := [0, 0, 0, 0, 0, 0, 0, 0, 0]) (by decide +kernel)⟩

/-- A `Ctx` call on a chain taken from a Phi before a join, where the logged
Phi's edges are that Phi and a chain of it:

```go
e := logger.Info()
if c {
    e = logger.Warn()
}
t := e.Str("k", "v")
if d {
    e = e.Str("n", "1")
}
t.Ctx(ctx)
e.Msg("x")              // silent
```
-/
def rootPhiProg : Prog where
  ops := [opNew, opOn .logger "Info" 0, opOn .logger "Warn" 0, .phi [1, 2], opOn .event "Str" 3,
    opOn .event "Str" 3, .phi [3, 5], opOn .event "Ctx" 4, opOn .event "Msg" 6]
  blocks := [blk [] [] [0, 1, 2] [1, 2], blk [0] [] [] [3], blk [0] [] [] [3], blk [1, 2] [3] [4] [4, 5],
    blk [3] [] [5] [5], blk [3, 4] [6] [7, 8] []]

/-- **A `Ctx` call on the root of the logged Phi counts.** -/
theorem inPlace_rootPhi_silent :
    rootPhiProg.wfPlace = true ∧ rootPhiProg.termRecv 8 = some 6 ∧ rootPhiProg.silentAt 8 = true ∧
      ∀ s g, GReach rootPhiProg s g → rootPhiProg.pointOf 8 = some (s.blk, s.idx) →
        (g.logged 6).ok Sources.all := by
  have hwf : rootPhiProg.wfPlace = true := by decide +kernel
  have hs : rootPhiProg.silentAt 8 = true := by decide +kernel
  exact ⟨hwf, rfl, hs, inPlace_sound _ hwf rfl hs⟩

/-! ## The theorem says something -/

/-- A program where the trace alone is not silent, and the walk is: so
`inPlace_sound` is about programs that need the walk.

```go
o := logger.Info()
if c {
    o.Ctx(ctx)
} else {
    o.Ctx(ctx)
}
o.Msg("x")              // silent
```
-/
def bothPathsProg : Prog where
  ops := [opNew, opOn .logger "Info" 0, opOn .event "Ctx" 1, opOn .event "Ctx" 1, opOn .event "Msg" 1]
  blocks := [blk [] [] [0, 1] [1, 2], blk [0] [] [2] [3], blk [0] [] [3] [3], blk [1, 2] [] [4] []]

theorem inPlace_sound_applies :
    bothPathsProg.wfPlace = true ∧ bothPathsProg.termRecv 4 = some 1 ∧ bothPathsProg.verdictAt 1 ≠ .yes ∧
      bothPathsProg.silentAt 4 = true :=
  ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

end ZerologLintCtx
