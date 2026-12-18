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
(`ctxSetAfterDefer`, `internal/chain/event.go:737`). That is the chain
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
returns. No differential test holds the two together yet: the exporter of
`lean_inplace_test.go` refuses a `defer`.
-/

namespace ZerologLintCtx

open Verdict

/-- The blocks that `b` leads to, `b` included, in as many rounds as the
program has blocks. -/
def Prog.blocksAfter (p : Prog) (b : Nat) : List Nat :=
  closeIter (fun c => ((p.blocks[c]?).map (·.succs)).getD []) (p.blocks.length + 1) [b]

/-- The blocks after `b` that return: no successor, and not in a closure. -/
def Prog.returnsAfter (p : Prog) (b : Nat) : List Nat :=
  (p.blocksAfter b).filter fun c => (p.blocks[c]?).any fun blk => blk.succs.isEmpty && !blk.clo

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
as `inPlace_sound` has them (`Prog.wfPlace`, `Prog.inPlaceHyp`). -/
theorem deferred_sound (p : Prog) (hwf : p.wfPlace = true) {t r bt it : Nat}
    (hr : p.termRecv t = some r) (hpt : p.pointOf t = some (bt, it))
    (hyp : ∀ a ∈ p.sources r, p.inPlaceHyp a = true) (h : p.silentDeferred t = true) :
    ∀ s g, GReach p s g → s.blk ∈ p.returnsAfter bt → s.idx = p.blockLen s.blk →
      (g.logged r).ok Sources.all := by
  intro s g hR hb hk
  unfold Prog.silentDeferred at h
  rw [hr, hpt] at h
  exact inPlace_sound_at p hwf hyp (List.all_eq_true.1 h s.blk hb) s g hR rfl hk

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
      (∀ a ∈ deferPanicProg.sources 1, deferPanicProg.inPlaceHyp a = true) ∧
      ∃ s g, GReach deferPanicProg s g ∧ deferPanicProg.pointOf 3 = some (s.blk, s.idx) ∧
        ¬ (g.logged 1).ok Sources.all :=
  ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel,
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
    deferred_sound deferPanicProg (by decide +kernel) (t := 2) (it := 2) rfl (by decide +kernel) (by decide +kernel) hd⟩

end ZerologLintCtx
