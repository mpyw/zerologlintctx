import ZerologLintCtx.Nested

/-!
# A nested closure that is deferred

A closure that is made in the body of another, and only deferred there, is
nested too (`Prog.innerOk`). A `defer` of it keeps it in `St.bdefers`, and its
body runs when the body that deferred it returns, the latest first, and comes
back to the return (`St.back`). It reads the instances that the body that
deferred it reads, which do not change while that body runs.

The tracer reads a variable in its body by the walk back from the returns of the
body after the `defer`, along the paths that pass it (`walkDeferred`,
`storeReturnsAfter`, `store.go:1942`, `:1967`), as for a closure deferred in the
function. A walk that gets to the entry of the body goes on from where the body
runs (`Guards.nestedRuns`), so the top of the block of the `defer` is
`Prog.topOne`, what the walk from the calls and `defer`s in the function finds.

`BDeferInv` is what a run owes that walk: for each `defer` that ran in the body
the run is in, what each cell holds is among what the walk along the paths
through the `defer` finds from where the run is in that body (`St.bpt`). A body
stores nothing, so only where the run is changes. At a return of the body, it
gives `MemAt` at the entry of the nested body (`RunInv.popIn`).
-/

namespace ZerologLintCtx

open Verdict

/-- What the walk finds at the top of a block, where a walk from a call or a
`defer` in a body goes on from the calls and `defer`s in the function
(`Guards.nestedRuns`). It is `Prog.topOf` at every block but the entry of a
nested closure (`Prog.topOf_notInner`). -/
abbrev Prog.topOne (p : Prog) (P : Place) (E : List (List Out)) : Nat → List Out :=
  p.topOfW Guards.real P E (p.topMain Guards.real E)

/-- Where the run is in the body of the closure that the function runs: where
the nested closure that runs comes back to, or where the run is. -/
def St.bpt (s : St) : Nat × Nat :=
  match s.back with
  | some g => (g.blk, g.idx)
  | none => (s.blk, s.idx)

/-- What a run at the point `(b, i)` of a body owes the walk along the paths
through the `defer` at `(bd, id)`: the point is after the `defer`, and what each
cell holds is among what that walk finds. -/
def BAt (p : Prog) (s : St) (bd id b i : Nat) : Prop :=
  b ∈ p.blocksAfter bd ∧
  ∀ (P : Place) (E D : List (List Out)) (l : Loc), P ∈ p.loadPlaces → p.table Guards.real P = some E →
    p.dTable Guards.real P bd (p.topOne P E bd) = some D → P.Denotes s.iv s.einst l →
    (∃ c, lastWrite s.mem l = some c ∧ Out.val c.src ∈ p.dOutAt P D (p.topOne P E bd) bd id b i) ∨
    (lastWrite s.mem l = none ∧ p.zeroOf P ∈ p.dOutAt P D (p.topOne P E bd) bd id b i)

/-- For each `defer` that ran in the body the run is in, and whose body has not
run yet. In the function, there is none. -/
structure BDeferInv (p : Prog) (s : St) : Prop where
  fn : s.ret = none → s.bdefers = []
  defers : ∀ d ∈ s.bdefers, ∃ e bd id, p.ops[d]? = some (.deferFn e) ∧ p.pointOf d = some (bd, id) ∧
    BAt p s bd id s.bpt.1 s.bpt.2

theorem BDeferInv.init (p : Prog) (iv orc : List Nat) : BDeferInv p (p.initSt iv orc) :=
  ⟨fun _ => rfl, fun d hd => by simp [Prog.initSt] at hd⟩

theorem BAt.congr {p : Prog} {s t : St} {bd id b i : Nat} (h : BAt p s bd id b i) (hm : t.mem = s.mem)
    (hi : t.einst = s.einst) (hv : t.iv = s.iv) : BAt p t bd id b i := by
  refine ⟨h.1, fun P E D l hP hE hD hl => ?_⟩
  rw [hm]
  rw [hv, hi] at hl
  exact h.2 P E D l hP hE hD hl

/-- A state with no `defer` of a body that has not run. -/
theorem BDeferInv.empty {p : Prog} {t : St} (h : t.bdefers = []) : BDeferInv p t :=
  ⟨fun _ => h, fun d hd => by rw [h] at hd; cases hd⟩

/-- A step that leaves memory, where the run is in the body, and the `defer`s of
the body as they are, or drops some of them. -/
theorem BDeferInv.same {p : Prog} {s t : St} (h : BDeferInv p s) (hm : t.mem = s.mem) (hi : t.einst = s.einst)
    (hv : t.iv = s.iv) (hp : t.bpt = s.bpt) (hd : ∀ d ∈ t.bdefers, d ∈ s.bdefers)
    (hfn : t.ret = none → t.bdefers = []) : BDeferInv p t := by
  refine ⟨hfn, fun d hdm => ?_⟩
  obtain ⟨e, bd, id, hop, hpt, hA⟩ := h.defers d (hd d hdm)
  exact ⟨e, bd, id, hop, hpt, by rw [hp]; exact hA.congr hm hi hv⟩

/-- In the function, there is no `defer` of a body. -/
theorem BDeferInv.main {p : Prog} {s t : St} (h : BDeferInv p s) (hret : s.ret = none) (hd : t.bdefers = s.bdefers) :
    BDeferInv p t :=
  BDeferInv.empty (hd.trans (h.fn hret))

/-! ## The walk at the top of the block of a `defer` -/

theorem Prog.innerOk_deferSites {p : Prog} {e : Nat} (h : p.innerOk e = true) {site : Nat × Nat}
    (hs : site ∈ p.deferSites e) : p.cloOf site.1 = true := by
  unfold Prog.innerOk at h
  simp only [Bool.and_eq_true] at h
  exact (List.all_eq_true.1 h.1.1.1.2) site hs

/-- A closure deferred in a body is read at the returns after the `defer`, never as
one that escapes: each of its `defer`s is in a body. -/
theorem Prog.deferIn_noLoop {p : Prog} (hwf : p.wf = true) {x e bd id : Nat} (hop : p.ops[x]? = some (.deferFn e))
    (hpt : p.pointOf x = some (bd, id)) (hc : p.cloOf bd = true) (P : Place) :
    (p.inLoop P.root && (p.deferSites e).any (fun site => !p.cloOf site.1)) = false := by
  obtain ⟨blk, hb, hx⟩ := Prog.pointOf_instr hpt
  have hin : p.innerOk e = true := by
    rcases Prog.wf_deferFn_inner hwf hb hx hop with h1 | h1
    · simp [Prog.cloOf, hb, h1] at hc
    · exact h1
  have hany : (p.deferSites e).any (fun site => !p.cloOf site.1) = false := by
    rw [List.any_eq_false]
    intro site hs
    simp [Prog.innerOk_deferSites hin hs]
  simp [hany]

/-! ## A step in a body -/

/-- An instruction of a body that is not a `defer`, where the run is, not in a
nested closure: the walk passes it. -/
theorem BAt.advance {p : Prog} {s t : St} {bd id b i x xd e : Nat} {blk : Block} (h : BAt p s bd id b i)
    (hb : p.blocks[b]? = some blk) (hx : blk.instrs[i]? = some x)
    (hnd : ∀ e, p.ops[x]? ≠ some (.deferFn e)) (hskip : ∀ P, p.effG Guards.real P x = .skip)
    (hxd : p.ops[xd]? = some (.deferFn e)) (hpt : p.pointOf xd = some (bd, id))
    (hm : t.mem = s.mem) (hi : t.einst = s.einst) (hv : t.iv = s.iv) : BAt p t bd id b (i + 1) := by
  have hne : ¬ (b = bd ∧ i = id) := by
    rintro ⟨rfl, rfl⟩
    have := Prog.pointOf_inj hb hx hpt
    subst this
    exact hnd e hxd
  refine ⟨h.1, fun P E D l hP hE hD hl => ?_⟩
  rw [Prog.dOutAt_succ hb hx hne, hskip P, Eff.apply, hm]
  rw [hv, hi] at hl
  exact h.2 P E D l hP hE hD hl

/-- An instruction of a body that is not a `defer`, where the run is, not in a
nested closure, and that leaves memory as it is. -/
theorem BDeferInv.advance {p : Prog} {s t : St} (h : BDeferInv p s) {b : Block} {x : Nat}
    (hb : p.blocks[s.blk]? = some b) (hi : b.instrs[s.idx]? = some x)
    (hnd : ∀ e, p.ops[x]? ≠ some (.deferFn e)) (hskip : ∀ P, p.effG Guards.real P x = .skip)
    (hback : s.back = none) (hp : t.bpt = (s.blk, s.idx + 1)) (hd : t.bdefers = s.bdefers) (hr : t.ret = s.ret)
    (hm : t.mem = s.mem) (hei : t.einst = s.einst) (hv : t.iv = s.iv) : BDeferInv p t := by
  refine ⟨fun h0 => hd.trans (h.fn (hr ▸ h0)), fun d hdm => ?_⟩
  rw [hd] at hdm
  obtain ⟨e, bd, id, hop, hpt, hA⟩ := h.defers d hdm
  have hps : s.bpt = (s.blk, s.idx) := by simp [St.bpt, hback]
  rw [hps] at hA
  rw [hp]
  exact ⟨e, bd, id, hop, hpt, hA.advance hb hi hnd hskip hop hpt hm hei hv⟩

/-- An instruction that is not a `defer`, that the walk passes, and that leaves
memory and the instances a load reads as they are: where the run is in the body
moves past it, or, in a nested closure, stays where that closure comes back to. -/
theorem BDeferInv.next {p : Prog} {s t : St} (h : BDeferInv p s) {b : Block} {x : Nat}
    (hb : p.blocks[s.blk]? = some b) (hi : b.instrs[s.idx]? = some x)
    (hnd : ∀ e, p.ops[x]? ≠ some (.deferFn e)) (hskip : ∀ P, p.effG Guards.real P x = .skip)
    (hblk : t.blk = s.blk) (hidx : t.idx = s.idx + 1) (hbk : t.back = s.back) (hd : t.bdefers = s.bdefers)
    (hr : t.ret = s.ret) (hm : t.mem = s.mem) (hei : t.einst = s.einst) (hv : t.iv = s.iv) : BDeferInv p t := by
  cases hback : s.back with
  | none => exact h.advance hb hi hnd hskip hback (by simp [St.bpt, hbk, hback, hblk, hidx]) hd hr hm hei hv
  | some g =>
    exact h.same hm hei hv (by simp [St.bpt, hbk, hback]) (fun d hdm => hd ▸ hdm)
      (fun h0 => hd.trans (h.fn (hr ▸ h0)))

/-- The body of a closure that escaped runs from the function, where no `defer`
of a body is. -/
theorem BDeferInv.escRun {p : Prog} {s t : St} (h : BDeferInv p s) (ht : t ∈ p.escRuns s) : BDeferInv p t := by
  unfold Prog.escRuns at ht
  split at ht
  · rename_i hret
    obtain ⟨c, -, ht⟩ := List.mem_filterMap.1 ht
    split at ht
    · split at ht
      · simp only [Option.some.injEq] at ht
        subst ht
        exact h.main hret rfl
      · simp at ht
    · simp at ht
  · simp at ht

/-- A step from the end of a block of a body to a block it leads to, not in a
nested closure. -/
theorem BDeferInv.block {p : Prog} {s t : St} (hwf : p.wf = true) (h : BDeferInv p s) {b bt : Block} {k : Nat}
    (hb : p.blocks[s.blk]? = some b) (hi : b.instrs[s.idx]? = none) (hk : k ∈ b.succs)
    (hbt : p.blocks[k]? = some bt) (hback : s.back = none) (hp : t.bpt = (k, 0)) (hd : t.bdefers = s.bdefers)
    (hr : t.ret = s.ret) (hm : t.mem = s.mem) (hei : t.einst = s.einst) (hv : t.iv = s.iv) : BDeferInv p t := by
  refine ⟨fun h0 => hd.trans (h.fn (hr ▸ h0)), fun d hdm => ?_⟩
  rw [hd] at hdm
  obtain ⟨e, bd, id, hop, hpt, hA⟩ := h.defers d hdm
  have hps : s.bpt = (s.blk, s.idx) := by simp [St.bpt, hback]
  rw [hps] at hA
  rw [hp]
  refine ⟨e, bd, id, hop, hpt, Prog.afterClosed_succ (Prog.wf_afterClosed hwf hop hpt) hA.1 hb hk,
    fun P E D l hP hE hD hl => ?_⟩
  obtain ⟨bt', hbt', hpred⟩ := Prog.wf_succ hwf hb hk
  rw [hbt] at hbt'
  cases hbt'
  have hlen : b.instrs.length ≤ s.idx := List.getElem?_eq_none_iff.1 hi
  have hid : s.blk = bd → id < s.idx := by
    rintro rfl
    obtain ⟨blk', hb', hx'⟩ := Prog.pointOf_instr hpt
    rw [hb] at hb'
    cases hb'
    have := (List.getElem?_eq_some_iff.1 hx').1
    omega
  have carry : ∀ o, o ∈ p.dOutAt P D (p.topOne P E bd) bd id s.blk s.idx →
      o ∈ p.dOutAt P D (p.topOne P E bd) bd id k 0 := by
    intro o ho
    have h1 := Prog.dOutAt_end hD hb hlen hid ho
    have h2 := Prog.mem_dTop (bd := bd) hbt hpred hA.1 h1
    have hn : ¬ (k = bd ∧ id < 0) := fun h => by omega
    simpa [Prog.dOutAt, hbt, hn, Prog.walkFrom] using h2
  rw [hm]
  rw [hv, hei] at hl
  rcases hA.2 P E D l hP hE hD hl with ⟨c, hc, ho⟩ | ⟨hn, ho⟩
  · exact Or.inl ⟨c, hc, carry _ ho⟩
  · exact Or.inr ⟨hn, carry _ ho⟩

/-- A `defer` in a body, not in a nested closure: what the walk along the paths
through it finds just past it is what the walk finds there (`Prog.topOf_callBlock`). -/
theorem BDeferInv.defer {p : Prog} {s : St} (hwf : p.wf = true) (hR : RunInv p s) (h : BDeferInv p s)
    {b : Block} {x e : Nat} (hb : p.blocks[s.blk]? = some b) (hi : b.instrs[s.idx]? = some x)
    (hop : p.ops[x]? = some (.deferFn e)) (hpt : p.pointOf x = some (s.blk, s.idx)) {f : Frame}
    (hret : s.ret = some f) (hback : s.back = none) :
    BDeferInv p { s with idx := s.idx + 1, bdefers := x :: s.bdefers } := by
  have hskip : ∀ P, p.effG Guards.real P x = .skip := fun P =>
    Prog.effG_skip (fun a v hh => by rw [hop] at hh; cases hh) (fun hh => by rw [hop] at hh; cases hh)
  have hps : s.bpt = (s.blk, s.idx) := by simp [St.bpt, hback]
  have hpt' : ({ s with idx := s.idx + 1, bdefers := x :: s.bdefers } : St).bpt = (s.blk, s.idx + 1) := by
    simp [St.bpt, hback]
  -- Just past the `defer` at `(s.blk, s.idx)`, the walk through it is the walk from there.
  have past : ∀ (y e' : Nat), p.ops[y]? = some (.deferFn e') → p.pointOf y = some (s.blk, s.idx) →
      BAt p { s with idx := s.idx + 1, bdefers := x :: s.bdefers } s.blk s.idx s.blk (s.idx + 1) := by
    intro y e' hy hpy
    refine ⟨Prog.afterClosed_self (Prog.wf_afterClosed hwf hy hpy), fun P E D l hP hE hD hl => ?_⟩
    have heq : p.dOutAt P D (p.topOne P E s.blk) s.blk s.idx s.blk (s.idx + 1) =
        p.outAt Guards.real P E s.blk (s.idx + 1) := by
      simp [Prog.dOutAt, Prog.outAt, hb, Prog.topOf_callBlock hwf hb hi (Or.inr hop)]
    rw [heq, Prog.outAt_succ hb hi, hskip, Eff.apply]
    exact hR.mem.cell P E l hP hE hl
  refine ⟨fun h0 => by simp [hret] at h0, fun y hy => ?_⟩
  rw [hpt']
  rcases List.mem_cons.1 hy with rfl | hy
  · exact ⟨e, s.blk, s.idx, hop, hpt, past y e hop hpt⟩
  · obtain ⟨e', bd, id, hop', hpt'', hA⟩ := h.defers y hy
    rw [hps] at hA
    by_cases hsame : s.blk = bd ∧ s.idx = id
    · obtain ⟨rfl, rfl⟩ := hsame
      exact ⟨e', s.blk, s.idx, hop', hpt'', past y e' hop' hpt''⟩
    · refine ⟨e', bd, id, hop', hpt'', hA.1, fun P E D l hP hE hD hl => ?_⟩
      rw [Prog.dOutAt_succ hb hi hsame, hskip, Eff.apply]
      exact hA.2 P E D l hP hE hD hl

/-! ## The body of a nested closure that is deferred runs at the return -/

/-- At a return of a body, the body of the latest closure deferred there runs,
on the instances the body reads. What the walk along the paths through its
`defer` finds from the return is among what the walk finds at the entry of its
body (`Prog.mem_deferredOut`), and the run comes back to the return
(`St.back`), with memory as it is now. -/
theorem RunInv.popIn {p : Prog} {s : St} (hwf : p.wf = true) (h : RunInv p s) (hd : BDeferInv p s)
    {b : Block} {d e : Nat} {rest : List Nat} {f : Frame}
    (hb : p.blocks[s.blk]? = some b) (hi : b.instrs[s.idx]? = none) (hs : b.succs = [])
    (hret : s.ret = some f) (hback : s.back = none) (hdf : s.bdefers = d :: rest)
    (hop : p.ops[d]? = some (.deferFn e)) :
    RunInv p { s with blk := e, idx := 0, prev := s.blk, back := some ⟨s.blk, s.idx, s.prev⟩, bdefers := rest } ∧
      BackInv p { s with blk := e, idx := 0, prev := s.blk, back := some ⟨s.blk, s.idx, s.prev⟩, bdefers := rest } ∧
      BDeferInv p
        { s with blk := e, idx := 0, prev := s.blk, back := some ⟨s.blk, s.idx, s.prev⟩, bdefers := rest } := by
  obtain ⟨be, hbe, hcl, hpr⟩ := Prog.wf_defer hwf hop
  have hc : p.cloOf s.blk = true := by
    cases hcb : p.cloOf s.blk with
    | true => rfl
    | false => exact absurd (h.clo.2 hcb) (by simp [hret])
  have hps : s.bpt = (s.blk, s.idx) := by simp [St.bpt, hback]
  obtain ⟨e', bd, id, hop', hpt, hA⟩ := hd.defers d (by rw [hdf]; exact List.mem_cons_self ..)
  rw [hop] at hop'
  cases hop'
  rw [hps] at hA
  have hbd : p.cloOf bd = true := (Prog.cloOf_blocksAfter hwf hA.1).symm.trans hc
  have hlen : b.instrs.length ≤ s.idx := List.getElem?_eq_none_iff.1 hi
  have hretb : s.blk ∈ p.returnsAfter bd := by
    unfold Prog.returnsAfter
    exact List.mem_filter.2 ⟨hA.1, by simp [hb, hs]⟩
  have hid : s.blk = bd → id < s.idx := by
    rintro rfl
    obtain ⟨blk', hb', hx'⟩ := Prog.pointOf_instr hpt
    rw [hb] at hb'
    cases hb'
    have := (List.getElem?_eq_some_iff.1 hx').1
    omega
  -- What the walk finds at the returns after the `defer` is at the entry of the nested body.
  have htop : ∀ P E o, o ∈ p.deferOut Guards.real P E (p.topOne P E) (bd, id) → o ∈ p.outAt Guards.real P E e 0 := by
    intro P E o ho
    have h1 := Prog.mem_deferredOut hop hpt (Prog.deferIn_noLoop hwf hop hpt hbd P) ho
    have hck : Guards.real.capturedKnown = true := rfl
    have hnr : Guards.real.nestedRuns = true := rfl
    simp only [Prog.outAt, hbe, Prog.walkFrom, Prog.topOf, hnr, ↓reduceIte]
    unfold Prog.topOfW
    simp only [hbe, hcl, hpr, List.isEmpty_nil, Bool.and_self, ↓reduceIte, hck]
    exact Out.mem_union.2 (Or.inr (Out.mem_union.2 (Or.inl h1)))
  refine ⟨⟨h.prov, ⟨?_⟩, h.log.of_ext rfl rfl rfl (new := []) (by simp), ?_,
    h.frame_keep rfl rfl rfl rfl, h.cap.keep rfl rfl (new := []) (by simp)⟩,
    ⟨fun g hg => ⟨by simp [hret], ?_, ?_⟩⟩, ?_⟩
  · intro P E l hP hE hD
    have hdt : Guards.real.deferThrough = true := rfl
    have hcells : (∃ c, lastWrite s.mem l = some c ∧
          Out.val c.src ∈ p.deferOut Guards.real P E (p.topOne P E) (bd, id)) ∨
        (lastWrite s.mem l = none ∧ p.zeroOf P ∈ p.deferOut Guards.real P E (p.topOne P E) (bd, id)) := by
      cases hDt : p.dTable Guards.real P bd (p.topOne P E bd) with
      | some D =>
        have hx : ∀ o, o ∈ p.dOutAt P D (p.topOne P E bd) bd id s.blk s.idx →
            o ∈ p.deferOut Guards.real P E (p.topOne P E) (bd, id) := by
          intro o ho
          unfold Prog.deferOut
          simp only [hdt, ↓reduceIte, hDt]
          exact mem_foldr_union hretb (Prog.dOutAt_end hDt hb hlen hid ho)
        rcases hA.2 P E D l hP hE hDt hD with ⟨c, hc, ho⟩ | ⟨hn, ho⟩
        · exact Or.inl ⟨c, hc, hx _ ho⟩
        · exact Or.inr ⟨hn, hx _ ho⟩
      | none =>
        have hs' : p.stable Guards.real P E = true := by
          unfold Prog.table at hE
          exact Prog.fixTable_stable _ _ _ hE
        have hx : ∀ o, o ∈ p.outAt Guards.real P E s.blk s.idx →
            o ∈ p.deferOut Guards.real P E (p.topOne P E) (bd, id) := by
          intro o ho
          unfold Prog.deferOut
          simp only [hdt, ↓reduceIte, hDt]
          exact mem_foldr_union hretb (Prog.outAt_end hs' hb s.idx hlen ho)
        rcases h.mem.cell P E l hP hE hD with ⟨c, hc, ho⟩ | ⟨hn, ho⟩
        · exact Or.inl ⟨c, hc, hx _ ho⟩
        · exact Or.inr ⟨hn, hx _ ho⟩
    rcases hcells with ⟨c, hc, ho⟩ | ⟨hn, ho⟩
    · exact Or.inl ⟨c, hc, htop P E _ ho⟩
    · exact Or.inr ⟨hn, htop P E _ ho⟩
  · simp [Prog.cloOf, hbe, hcl, hret]
  · simp only [Option.some.injEq] at hg
    subst hg
    exact hc
  · simp only [Option.some.injEq] at hg
    subst hg
    exact h.mem.cell.congr rfl rfl rfl
  · exact hd.same rfl rfl rfl (by simp [St.bpt, hback])
      (fun d' hd' => by rw [hdf]; exact List.mem_cons_of_mem _ hd') (fun h0 => by simp [hret] at h0)

end ZerologLintCtx
