import ZerologLintCtx.InPlaceCosts

/-!
# The chain statement: what a deferred terminator logs

`silent_sound` and `inPlace_sound` are per call. A terminator logs at its own
point, and the claim is about the run that gets there, whatever the calls
before it did. They need no hypothesis about those calls: a call that does not
return ends the run, and the terminator does not log.

A deferred terminator logs the event as the whole chain of calls on it left
it, at the end of the run:

```go
e := logger.Info()
defer e.Msg("x")        // logs e at the return, after Ctx
e.Ctx(ctx)
```

The analyzer checks such a terminator at each return after the `defer`
(`ctxSetAfterDefer`, `internal/chain/event.go:747`). That is the chain
statement, and its hypothesis is that each call before the return returned.
A call that panics runs the terminator at the call, which the analyzer does
not check (the known limitation "Panics", in `docs/ARCHITECTURE.md`).

* `deferred_sound`: when the walk back from each return after the `defer` is
  silent, every run that gets to one of those returns logs the event with
  context, or a nil event. It is `inPlace_sound_at` at each return.
* `deferred_returns_needed`: the cost of the hypothesis. The analyzer is
  silent, and a run that panics in a call before the `Ctx` call logs the
  event with no context.
* `deferredAtReturns_needed`: the guard. Checked where it is deferred, the
  terminator is a false alarm, since every return has context.

The model checks a deferred terminator by the walk back from each return
(`Prog.silentDeferred`). The analyzer walks forward from the `defer` to the
returns. `TestCtxInPlaceAgreesWithLean` holds the two together, both ways,
for a `defer` with no branch or loop around it (`proof/INVARIANTS.md`).
-/

namespace ZerologLintCtx

open Verdict

/-- **The answer for a terminator `t` that is deferred.** The `defer` is at
the point of `t`, which reads the receiver there. The answer is the
analyzer's answer for the receiver at the end of each block after it that
returns, which is where the terminator runs on a run that returns. -/
def Prog.silentDeferred (p : Prog) (t : Nat) : Bool :=
  match p.termRecv t, p.pointOf t with
  | some r, some (bt, _) => (p.returnsAfter bt).all fun b => p.silentAtPoint r b (p.blockLen b)
  | _, _ => false

/-- **The chain statement.** When the answer for the deferred terminator `t`
is silent (`Prog.silentDeferred`), every run that gets to a return after the
`defer` logs, for the event the receiver `r` is, a state with context, or a
nil event. The state is what the whole chain of calls on the event left: each
call that ran on it before the return, `Ctx` calls in place included.

The hypothesis is that the run gets to a return: each call before it
returned. `deferred_returns_needed` shows a run that panics in a call, where
the terminator logs an event with no context. The program and the events are
as `inPlace_sound` has them (`Prog.wfPlace`). -/
theorem deferred_sound (p : Prog) (hwf : p.wfPlace = true) {t r bt it : Nat}
    (hr : p.termRecv t = some r) (hpt : p.pointOf t = some (bt, it))
    (h : p.silentDeferred t = true) :
    ∀ s g, GReach p s g → s.blk ∈ p.returnsAfter bt → s.idx = p.blockLen s.blk →
      (g.logged r).ok Sources.all := by
  intro s g hR hb hk
  unfold Prog.silentDeferred at h
  rw [hr, hpt] at h
  exact inPlace_sound_at p hwf (List.all_eq_true.1 h s.blk hb) s g hR rfl hk

/-! ## What the hypothesis costs, and the guard -/

/-- A deferred terminator, and a call before the `Ctx` call that can panic
(the known limitation "Panics", `limitationDeferredTerminatorPanicBeforeCtx`
in `testdata/src/zerolog/deferred`):

```go
e := logger.Info()
defer e.Msg("x")        // silent
e.Object("k", obj)      // obj.MarshalZerologObject panics
e.Ctx(ctx)
```

`Event.Object` runs the marshaler it is given (zerolog `event.go:252-262`). -/
def deferPanicProg : Prog where
  ops := [opNew, opOn .logger "Info" 0, opOn .event "Msg" 1, opOn .event "Object" 1, opOn .event "Ctx" 1]
  blocks := [blk [] [] [0, 1, 2, 3, 4] []]

/-- **A deferred terminator logs with no context when a call before the `Ctx`
call panics.** The program meets every hypothesis of `deferred_sound` but that
the run gets to a return: the run stops at the call `e.Object`, where a panic
runs the terminator. -/
theorem deferred_returns_needed :
    deferPanicProg.wfPlace = true ∧ deferPanicProg.termRecv 2 = some 1 ∧
      deferPanicProg.silentDeferred 2 = true ∧
      ∃ s g, GReach deferPanicProg s g ∧ deferPanicProg.pointOf 3 = some (s.blk, s.idx) ∧
        ¬ (g.logged 1).ok Sources.all :=
  ⟨by decide +kernel, rfl, by decide +kernel,
    Prog.bad_of_badGhostRun (picks := [0, 0, 0]) (by decide +kernel)⟩

/-- The run that `picks` takes gets to the end of a block after `b` that
returns. -/
def Prog.returnRun (p : Prog) (picks : List Nat) (b : Nat) : Bool :=
  match p.grun (p.initSt [] [], Ghost.init) picks with
  | some (s, _) => (p.returnsAfter b).contains s.blk && s.idx == p.blockLen s.blk
  | none => false

theorem Prog.returns_of_returnRun {p : Prog} {picks : List Nat} {b : Nat} (h : p.returnRun picks b = true) :
    ∃ s g, GReach p s g ∧ s.blk ∈ p.returnsAfter b ∧ s.idx = p.blockLen s.blk := by
  unfold Prog.returnRun at h
  cases hr : p.grun (p.initSt [] [], Ghost.init) picks with
  | none => rw [hr] at h; cases h
  | some sg =>
    rw [hr] at h
    obtain ⟨s, g⟩ := sg
    simp only [Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at h
    exact ⟨s, g, Prog.grun_greach picks (GReach.init [] []) hr, h.1, h.2⟩

/-- **The guard: a deferred terminator is checked at the returns after the
`defer`** (`event.go:279`). Checked where it is deferred, as a terminator that
is not deferred is, the same program is reported (`silentAt` is false), though
a run that returns logs the event with context, and one does return. -/
theorem deferredAtReturns_needed :
    deferPanicProg.silentAt 2 = false ∧ deferPanicProg.silentDeferred 2 = true ∧
      (∃ s g, GReach deferPanicProg s g ∧ s.blk ∈ deferPanicProg.returnsAfter 0 ∧
        s.idx = deferPanicProg.blockLen s.blk) ∧
      ∀ s g, GReach deferPanicProg s g → s.blk ∈ deferPanicProg.returnsAfter 0 →
        s.idx = deferPanicProg.blockLen s.blk → (g.logged 1).ok Sources.all := by
  have hd : deferPanicProg.silentDeferred 2 = true := by decide +kernel
  exact ⟨by decide +kernel, hd, Prog.returns_of_returnRun (picks := [0, 0, 0, 0, 0]) (by decide +kernel),
    deferred_sound deferPanicProg (by decide +kernel) (t := 2) (it := 2) rfl (by decide +kernel) hd⟩

/-! ## #431 and #438, deferred -/

/-- The programs of `freshOtherPhiProg`, with the terminator deferred before
the fresh `Ctx` call. With `takes`, the `defer` is before `f` is made:

```go
e := logger.Info().Ctx(ctx)       // takes: e, the deferred Phi
if a {
    e = logger.Warn().Ctx(ctx)
}
defer e.Msg("x")                  // reported
f := logger.Error().Ctx(ctx)
if b {
    f = e
}
f.Ctx(context.Background())       // with b, the event e is
```

Without `takes`, it is the program of #431 with `defer e.Msg("x")` before
`f.Ctx(context.Background())`. -/
def freshOtherPhiDeferProg (takes : Bool) : Prog where
  ops := if takes then
      [opNew, opOn .logger "Info" 0, opOn .event "Ctx" 1, opOn .logger "Warn" 0, opOn .event "Ctx" 3,
        .phi [2, 4], opOn .event "Msg" 5, opOn .logger "Error" 0, opOn .event "Ctx" 7, .phi [8, 5],
        opOn .event "Ctx" 9 true]
    else
      [opNew, opOn .logger "Info" 0, opOn .event "Ctx" 1, opOn .logger "Warn" 0, opOn .event "Ctx" 3,
        .phi [2, 4], opOn .logger "Error" 0, opOn .event "Ctx" 6, .phi [7, 5], opOn .event "Msg" 8,
        opOn .event "Ctx" 5 true]
  blocks := if takes then
      [blk [] [] [0, 1, 2] [1, 2], blk [0] [] [3, 4] [2], blk [0, 1] [5] [6, 7, 8] [3, 4],
        blk [2] [] [] [4], blk [2, 3] [9] [10] []]
    else
      [blk [] [] [0, 1, 2] [1, 2], blk [0] [] [3, 4] [2], blk [0, 1] [5] [6, 7] [3, 4],
        blk [2] [] [] [4], blk [2, 3] [8] [9, 10] []]

/-- The run that `picks` takes gets to the end of a block after `b` that
returns, and logs the event that `r` is there with no context. -/
def Prog.badReturnRun (p : Prog) (picks : List Nat) (b r : Nat) : Bool :=
  match p.grun (p.initSt [] [], Ghost.init) picks with
  | some (s, g) =>
    (p.returnsAfter b).contains s.blk && s.idx == p.blockLen s.blk && !decide ((g.logged r).ok Sources.all)
  | none => false

theorem Prog.bad_of_badReturnRun {p : Prog} {picks : List Nat} {b r : Nat} (h : p.badReturnRun picks b r = true) :
    ∃ s g, GReach p s g ∧ s.blk ∈ p.returnsAfter b ∧ s.idx = p.blockLen s.blk ∧
      ¬ (g.logged r).ok Sources.all := by
  unfold Prog.badReturnRun at h
  cases hr : p.grun (p.initSt [] [], Ghost.init) picks with
  | none => rw [hr] at h; cases h
  | some sg =>
    rw [hr] at h
    obtain ⟨s, g⟩ := sg
    simp only [Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq, Bool.not_eq_true',
      decide_eq_false_iff_not] at h
    exact ⟨s, g, Prog.grun_greach picks (GReach.init [] []) hr, h.1.1, h.1.2, h.2⟩

/-- **A fresh `Ctx` call after the `defer`, on a Phi that is an edge of the
deferred one (#431), or that takes it as an edge (#438), replaces its
context.** The answer at the returns is reported, though where it is
deferred it is silent, and a run that returns logs the event with no
context. -/
theorem deferred_freshOnOtherPhi_reported :
    (freshOtherPhiDeferProg false).wfPlace = true ∧ (freshOtherPhiDeferProg false).termRecv 9 = some 8 ∧
      (freshOtherPhiDeferProg false).silentDeferred 9 = false ∧ (freshOtherPhiDeferProg false).silentAt 9 = true ∧
      (∃ s g, GReach (freshOtherPhiDeferProg false) s g ∧ s.blk ∈ (freshOtherPhiDeferProg false).returnsAfter 4 ∧
        s.idx = (freshOtherPhiDeferProg false).blockLen s.blk ∧ ¬ (g.logged 8).ok Sources.all) ∧
      (freshOtherPhiDeferProg true).wfPlace = true ∧ (freshOtherPhiDeferProg true).termRecv 6 = some 5 ∧
      (freshOtherPhiDeferProg true).silentDeferred 6 = false ∧ (freshOtherPhiDeferProg true).silentAt 6 = true ∧
      ∃ s g, GReach (freshOtherPhiDeferProg true) s g ∧ s.blk ∈ (freshOtherPhiDeferProg true).returnsAfter 2 ∧
        s.idx = (freshOtherPhiDeferProg true).blockLen s.blk ∧ ¬ (g.logged 5).ok Sources.all :=
  ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel,
    Prog.bad_of_badReturnRun (picks := [0, 0, 0, 1, 0, 0, 0, 0, 0, 0]) (by decide +kernel),
    by decide +kernel, rfl, by decide +kernel, by decide +kernel,
    Prog.bad_of_badReturnRun (picks := [0, 0, 0, 1, 0, 0, 0, 0, 0, 0]) (by decide +kernel)⟩

/-! ## #467, deferred -/

/-- The program of #431, deferred, with a `Ctx` call given the context in
scope on `f` after the fresh one:

```go
f := logger.Info().Ctx(ctx)
if a {
    f = logger.Warn().Ctx(ctx)
}
e := logger.Error().Ctx(ctx)
if b {
    e = f
}
defer e.Msg("x")                  // silent
f.Ctx(context.Background())
f.Ctx(ctx)                        // gives the event f is the context again
```
-/
def undoFreshDeferProg : Prog where
  ops := [opNew, opOn .logger "Info" 0, opOn .event "Ctx" 1, opOn .logger "Warn" 0, opOn .event "Ctx" 3,
    .phi [2, 4], opOn .logger "Error" 0, opOn .event "Ctx" 6, .phi [7, 5], opOn .event "Msg" 8,
    opOn .event "Ctx" 5 true, opOn .event "Ctx" 5]
  blocks := [blk [] [] [0, 1, 2] [1, 2], blk [0] [] [3, 4] [2], blk [0, 1] [5] [6, 7] [3, 4],
    blk [2] [] [] [4], blk [2, 3] [8] [9, 10, 11] []]

/-- **A `Ctx` call given the context in scope on the value of a fresh one
after the `defer` undoes it (#467).** The answer at the returns is silent, and
`deferred_sound` says every run that returns logs the event with context. -/
theorem deferred_undoFresh_silent :
    undoFreshDeferProg.wfPlace = true ∧ undoFreshDeferProg.termRecv 9 = some 8 ∧
      undoFreshDeferProg.silentDeferred 9 = true ∧
      ∀ s g, GReach undoFreshDeferProg s g → s.blk ∈ undoFreshDeferProg.returnsAfter 4 →
        s.idx = undoFreshDeferProg.blockLen s.blk → (g.logged 8).ok Sources.all := by
  have hwf : undoFreshDeferProg.wfPlace = true := by decide +kernel
  have hd : undoFreshDeferProg.silentDeferred 9 = true := by decide +kernel
  exact ⟨hwf, rfl, hd, deferred_sound undoFreshDeferProg hwf (t := 9) (it := 0) rfl (by decide +kernel) hd⟩

end ZerologLintCtx
