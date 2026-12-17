import ZerologLintCtx.InPlaceSound
import ZerologLintCtx.Guards

/-!
# What each hypothesis of `inPlace_sound` costs

For each hypothesis of `inPlace_sound`, and for the programs with a loop that
`Prog.wfPlace` leaves out, a program on which the analyzer's modeled answer is
silent, and a run that gets to the terminator and logs an event with no
context. Each program meets the other hypotheses, so the theorem cannot drop
the one it breaks. `TestCtxInPlaceAgreesWithLean` holds the analyzer to
`Prog.silentAt`, so the analyzer is silent on each of these too.

The Go form of each is in the issue the hypothesis names.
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
o.Msg("x")              // silent
```

Here the event is made before the branch, and the Phi is of it and nil. -/
def nilPhiProg : Prog where
  ops := [.nilConst, opNew, opOn .logger "Info" 1, .phi [2, 0], opOn .event "Ctx" 3, opOn .event "Msg" 2]
  blocks := [blk [] [] [0, 1, 2] [1, 2], blk [0] [] [] [3], blk [0] [] [] [3], blk [1, 2] [3] [4, 5] []]

/-- **A `Ctx` call that may run on nil does not give the event context.** -/
theorem inPlace_ctxAlone_needed_nil :
    nilPhiProg.wfPlace = true ∧ nilPhiProg.termRecv 5 = some 2 ∧ nilPhiProg.silentAt 5 = true ∧
      (∀ a ∈ nilPhiProg.sources 2, nilPhiProg.hypFreshAlone a = true ∧ nilPhiProg.hypFreshEdge a = true) ∧
      ∃ s g, GReach nilPhiProg s g ∧ nilPhiProg.pointOf 5 = some (s.blk, s.idx) ∧
        ¬ (g.logged 2).ok Sources.all :=
  ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel,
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
f.Msg("x")              // silent
```
-/
def twoPhiProg : Prog where
  ops := [opNew, opOn .logger "Info" 0, opOn .logger "Warn" 0, .phi [1, 2], opOn .event "Ctx" 3, .phi [1, 2],
    opOn .event "Msg" 5]
  blocks := [blk [] [] [0, 1, 2] [1, 2], blk [0] [] [] [3], blk [0] [] [] [3], blk [1, 2] [3] [4] [4, 5],
    blk [3] [] [] [6], blk [3] [] [] [6], blk [4, 5] [5] [6] []]

/-- **A `Ctx` call on a Phi of two events gives context to one of them.** -/
theorem inPlace_ctxAlone_needed_two :
    twoPhiProg.wfPlace = true ∧ twoPhiProg.termRecv 6 = some 5 ∧ twoPhiProg.silentAt 6 = true ∧
      (∀ a ∈ twoPhiProg.sources 5, twoPhiProg.hypFreshAlone a = true ∧ twoPhiProg.hypFreshEdge a = true) ∧
      ∃ s g, GReach twoPhiProg s g ∧ twoPhiProg.pointOf 6 = some (s.blk, s.idx) ∧
        ¬ (g.logged 5).ok Sources.all :=
  ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel,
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
o.Msg("x")                    // silent
```
-/
def freshPhiProg : Prog where
  ops := [opNew, opOn .logger "Info" 0, opOn .logger "Warn" 0, .phi [1, 2], opOn .event "Ctx" 1,
    opOn .event "Ctx" 3 true, opOn .event "Msg" 1]
  blocks := [blk [] [] [0, 1, 2] [1, 2], blk [0] [] [] [3], blk [0] [] [] [3], blk [1, 2] [3] [4, 5, 6] []]

/-- **A fresh `Ctx` call on a Phi of two events may replace the context of
either.** -/
theorem inPlace_freshAlone_needed :
    freshPhiProg.wfPlace = true ∧ freshPhiProg.termRecv 6 = some 1 ∧ freshPhiProg.silentAt 6 = true ∧
      (∀ a ∈ freshPhiProg.sources 1, freshPhiProg.hypCtxAlone a = true ∧ freshPhiProg.hypFreshEdge a = true) ∧
      ∃ s g, GReach freshPhiProg s g ∧ freshPhiProg.pointOf 6 = some (s.blk, s.idx) ∧
        ¬ (g.logged 1).ok Sources.all :=
  ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel,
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
h.Msg("x")                       // silent
```
-/
def freshEdgeProg : Prog where
  ops := [opNew, opOn .logger "Info" 0, opOn .event "Ctx" 1, opOn .event "Ctx" 2 true, opOn .event "Ctx" 1,
    .phi [2, 1], opOn .event "Msg" 5]
  blocks := [blk [] [] [0, 1] [1, 2], blk [0] [] [2, 3] [3], blk [0] [] [4] [3], blk [1, 2] [5] [6] []]

/-- **An edge with context of its own may have lost it to a fresh `Ctx` call
in place.** -/
theorem inPlace_freshEdge_needed :
    freshEdgeProg.wfPlace = true ∧ freshEdgeProg.termRecv 6 = some 5 ∧ freshEdgeProg.silentAt 6 = true ∧
      (∀ a ∈ freshEdgeProg.sources 5, freshEdgeProg.hypCtxAlone a = true ∧ freshEdgeProg.hypFreshAlone a = true) ∧
      ∃ s g, GReach freshEdgeProg s g ∧ freshEdgeProg.pointOf 6 = some (s.blk, s.idx) ∧
        ¬ (g.logged 5).ok Sources.all :=
  ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel,
    Prog.bad_of_badGhostRun (picks := [0, 0, 0, 0, 0, 0]) (by decide +kernel)⟩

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
    e.Msg("x")          // silent; no context on the first iteration when d is false
    e = g
}
```
-/
def loopProg : Prog where
  ops := [.nilConst, opNew, opOn .logger "Info" 1, .phi [2, 5], opOn .event "Ctx" 2, .phi [3, 0],
    opOn .event "Msg" 3]
  blocks := [blk [] [] [0, 1, 2] [1], blk [0, 4] [3] [] [2, 5], blk [1] [] [] [3, 4], blk [2] [] [4] [4],
    blk [3, 2] [5] [6] [1], blk [1] [] [] []]

/-- **The walk drops a path around a loop.** The program meets every
hypothesis and every part of `Prog.wfPlace` but the order of its blocks. -/
theorem inPlace_loop_needed :
    loopProg.wf = true ∧ loopProg.termRecv 6 = some 3 ∧ loopProg.silentAt 6 = true ∧
      (∀ a ∈ loopProg.sources 3, loopProg.inPlaceHyp a = true) ∧
      ∃ s g, GReach loopProg s g ∧ loopProg.pointOf 6 = some (s.blk, s.idx) ∧
        ¬ (g.logged 3).ok Sources.all :=
  ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel,
    Prog.bad_of_badGhostRun (picks := [0, 0, 0, 0, 0, 1]) (by decide +kernel)⟩

/-! ## The theorem says something -/

/-- A program where the trace alone is not silent, the walk is, and every
hypothesis holds: so `inPlace_sound` is about programs that need the walk.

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
      bothPathsProg.silentAt 4 = true ∧ ∀ a ∈ bothPathsProg.sources 1, bothPathsProg.inPlaceHyp a = true :=
  ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩

end ZerologLintCtx
