import ZerologLintCtx.InPlaceInv

/-!
# A silent answer for `Ctx` in place is right, under named hypotheses

`InPlaceGhost.lean` has the run with the events beside it (`GReach`), and the
hypotheses (`Prog.inPlaceHyp`). This file proves `inPlace_sound`: when the
analyzer's walk is silent for a terminator, every run that gets to it logs an
event that has context, or a nil event.

Two invariants hold on every run.

* `GInv` (`InPlaceInv.lean`): what the ghost says of each value agrees with
  the program.
* `FwdInv`: at each point that the walk gets to with a value that is the
  origin `a`, the event `a` has context, or the chain has it and no fresh `Ctx`
  call has run on `a`. The walk goes back, and this goes forward: a step that
  the walk passes over does not change `a`, one where it stops sets the
  context of `a`, or makes `a`, and one where it ends not good does not occur.
-/

namespace ZerologLintCtx

open Verdict

/-! ## The walk, forward -/

section walk

variable {p : Prog}

/-- What `Prog.walkGood` gives: the blocks the walk enters, each with what the
path carries, which every path from the start and from each of them stays
in. -/
structure Prog.Cert (p : Prog) (w : WalkFor) (bt it : Nat) (S : List (Nat × Nat)) : Prop where
  start : ∃ S0, p.itemOut w bt it w.r = some S0 ∧ ∀ q ∈ S0, q ∈ S
  closed : ∀ q ∈ S, ∃ o, p.itemOut w q.1 (p.blockLen q.1) q.2 = some o ∧ ∀ q' ∈ o, q' ∈ S

theorem Prog.cert_of_walkGood {w : WalkFor} {bt it : Nat} (h : p.walkGood w bt it = true) :
    p.Cert w bt it (p.walkSet w bt it) := by
  unfold Prog.walkGood at h
  cases h0 : p.itemOut w bt it w.r with
  | none => simp [h0] at h
  | some S0 =>
    simp only [h0, Bool.and_eq_true, List.all_eq_true] at h
    refine ⟨⟨S0, h0, fun q hq => by simpa using h.1 q hq⟩, ?_⟩
    intro q hq
    have := h.2 q hq
    cases ho : p.itemOut w q.1 (p.blockLen q.1) q.2 with
    | none => simp [ho] at this
    | some o =>
      simp only [ho, List.all_eq_true, decide_eq_true_eq] at this
      exact ⟨o, rfl, this⟩

/-- Where a path of the walk starts going back in a block: the terminator, or
the end of a block it enters. -/
def Prog.Start (p : Prog) (w : WalkFor) (bt it : Nat) (S : List (Nat × Nat)) (b k c : Nat) : Prop :=
  (b = bt ∧ k = it ∧ c = w.r) ∨ ((b, c) ∈ S ∧ k = p.blockLen b)

/-- The path that carries `c` goes on past each instruction from `i` to `k`. -/
def Prog.Passes (p : Prog) (w : WalkFor) (c : Nat) (instrs : List Nat) (i k : Nat) : Prop :=
  ∀ j x, i ≤ j → j < k → instrs[j]? = some x → p.visit w c x = .on

/-- A path of the walk gets to the point before the `i`th instruction of `b`,
carrying `c`. -/
def Prog.Cov (p : Prog) (w : WalkFor) (bt it : Nat) (S : List (Nat × Nat)) (b i c : Nat) : Prop :=
  ∃ k blk, p.blocks[b]? = some blk ∧ i ≤ k ∧ p.Start w bt it S b k c ∧ p.Passes w c blk.instrs i k

theorem Prog.Cert.out {w : WalkFor} {bt it : Nat} {S : List (Nat × Nat)} (hc : p.Cert w bt it S)
    {b k c : Nat} (h : p.Start w bt it S b k c) : ∃ o, p.itemOut w b k c = some o ∧ ∀ q ∈ o, q ∈ S := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨hm, rfl⟩
  · exact hc.start
  · exact hc.closed _ hm

theorem Prog.scan_passes {w : WalkFor} {c : Nat} {instrs : List Nat} {i : Nat} :
    ∀ k, i ≤ k → p.Passes w c instrs i k → p.scanDown w c instrs k = p.scanDown w c instrs i := by
  intro k
  induction k with
  | zero => intro h _; rw [Nat.le_zero.1 h]
  | succ k ih =>
    intro hik hp
    by_cases hk : i = k + 1
    · rw [hk]
    · have hik' : i ≤ k := by omega
      have hp' : p.Passes w c instrs i k := fun j x h1 h2 h3 => hp j x h1 (by omega) h3
      rw [← ih hik' hp']
      simp only [Prog.scanDown]
      cases hx : instrs[k]? with
      | none => rfl
      | some x => simp only [hp k x hik' (by omega) hx]

theorem Prog.blockLen_eq {b : Nat} {blk : Block} (hb : p.blocks[b]? = some blk) : p.blockLen b = blk.instrs.length := by
  simp [Prog.blockLen, hb]

/-- A path that has got to the top of a block goes on into each block before
it that it carries the origin into. -/
theorem Prog.itemOut_on {w : WalkFor} {b k c : Nat} {blk : Block} (hb : p.blocks[b]? = some blk)
    (hs : p.scanDown w c blk.instrs k = .on) :
    p.itemOut w b k c = some ((List.range blk.preds.length).filterMap fun j =>
        if p.edgeCarries w blk j c then (blk.preds[j]?).map fun q => (q, p.carriedInto blk j c) else none) := by
  simp [Prog.itemOut, hb, hs]

/-- What a run keeps for the walk: at a point a path gets to, carrying a value
whose event is the origin, the origin has context, or the chain has it and no
`Ctx` call given a fresh context has run on the origin. -/
def Prog.FwdInv (p : Prog) (w : WalkFor) (bt it : Nat) (S : List (Nat × Nat)) (s : St) (g : Ghost) : Prop :=
  ∀ c, p.Cov w bt it S s.blk s.idx c → p.den g c = some w.a →
    (g.heap w.a).ok Sources.all ∨ (w.inChain = true ∧ g.clean w.a = true)

/-- What the theorem asks of the walk: the analyzer's `hasCtx`, an origin, and
the hypotheses. -/
structure Prog.WalkHyp (p : Prog) (w : WalkFor) : Prop where
  hasCtx : ∀ v, w.hasCtx v = true → p.verdictAt v = yes
  origin : p.isOrigin w.a = true
  hyp : p.inPlaceHyp w.a = true

theorem Prog.mem_ctxRecvs {x y : Nat} {fresh : Bool} (h : p.ctxCallOf x = some (y, fresh)) :
    y ∈ p.ctxRecvs fresh := by
  obtain ⟨ei, e, hop, _, _⟩ := p.ctxCallOf_spec h
  unfold Prog.ctxRecvs
  refine List.mem_filterMap.2 ⟨x, List.mem_range.2 (p.lt_of_ops hop), ?_⟩
  simp [h]

theorem Prog.WalkHyp.h1 {w : WalkFor} (hw : p.WalkHyp w) {x y : Nat} (h : p.ctxCallOf x = some (y, false))
    (ha : w.a ∈ p.sources y) : p.sources y = [w.a] ∧ p.mayNil y = false := by
  have := hw.hyp
  unfold Prog.inPlaceHyp Prog.hypCtxAlone at this
  simp only [Bool.and_eq_true] at this
  have := List.all_eq_true.1 this.1.1 y (p.mem_ctxRecvs h)
  simpa [List.contains_iff_mem, ha] using this

theorem Prog.WalkHyp.h2 {w : WalkFor} (hw : p.WalkHyp w) {x y : Nat} (h : p.ctxCallOf x = some (y, true))
    (ha : w.a ∈ p.sources y) : p.sources y = [w.a] := by
  have := hw.hyp
  unfold Prog.inPlaceHyp Prog.hypFreshAlone at this
  simp only [Bool.and_eq_true] at this
  have := List.all_eq_true.1 this.1.2 y (p.mem_ctxRecvs h)
  simpa [List.contains_iff_mem, ha] using this

theorem Prog.WalkHyp.h3 {w : WalkFor} (hw : p.WalkHyp w) {φ e : Nat} {edges : List Nat}
    (hop : p.ops[φ]? = some (.phi edges)) (he : e ∈ edges) (ha : w.a ∈ p.sources e) (hv : p.verdictAt e = yes)
    {x y : Nat} (h : p.ctxCallOf x = some (y, true)) : w.a ∉ p.sources y := by
  have := hw.hyp
  unfold Prog.inPlaceHyp Prog.hypFreshEdge at this
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at this
  rcases this.2 with h3 | h3
  · exfalso
    have h4 := List.any_eq_false.1 h3 φ (List.mem_range.2 (p.lt_of_phi hop))
    simp only [hop] at h4
    apply h4
    exact List.any_eq_true.2 ⟨e, he, by simp [ha, hv]⟩
  · have := List.all_eq_true.1 h3 y (p.mem_ctxRecvs h)
    simpa [List.contains_iff_mem] using this

end walk

section fwd

variable {p : Prog}

theorem Prog.visit_on {w : WalkFor} {c x : Nat} (h : p.visit w c x = .on) :
    p.ctxCallOn w x c = .none ∧ x ≠ w.a := by
  unfold Prog.visit at h
  cases hc : p.ctxCallOn w x c <;> simp only [hc] at h
  · by_cases hx : x = w.a
    · simp only [hx, ↓reduceIte] at h; split at h <;> cases h
    · exact ⟨rfl, hx⟩
  · cases h
  · cases h

theorem Prog.visit_stop {w : WalkFor} {c x : Nat} (h : p.visit w c x = .stop) :
    p.ctxCallOn w x c = .set ∨ (p.ctxCallOn w x c = .none ∧ x = w.a ∧ w.inChain = true) := by
  unfold Prog.visit at h
  cases hc : p.ctxCallOn w x c <;> simp only [hc] at h
  · right
    by_cases hx : x = w.a
    · simp only [hx, ↓reduceIte] at h
      cases hi : w.inChain <;> simp [hi] at h
      exact ⟨rfl, hx, rfl⟩
    · simp [hx] at h
  · left; rfl
  · cases h

theorem Prog.ctxCallOn_set {w : WalkFor} {x c : Nat} (h : p.ctxCallOn w x c = .set) :
    ∃ rv, p.ctxCallOf x = some (rv, false) ∧ w.a ∈ p.sources rv := by
  unfold Prog.ctxCallOn at h
  split at h
  · split at h <;> cases h
  · rename_i rv hcc
    split at h
    · rename_i hcnt
      refine ⟨rv, hcc, ?_⟩
      unfold Prog.counts at hcnt
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcnt
      exact hcnt.1
    · cases h
  · cases h

/-- A `Ctx` call on the origin is one the walk does not pass over. -/
theorem Prog.ctxCallOn_ne_none {w : WalkFor} (hw : p.WalkHyp w) {x y c : Nat} {fresh : Bool}
    (hcc : p.ctxCallOf x = some (y, fresh)) (ha : w.a ∈ p.sources y) : p.ctxCallOn w x c ≠ .none := by
  cases fresh with
  | true =>
    have := hw.h2 hcc ha
    simp [Prog.ctxCallOn, hcc, this]
  | false =>
    have := (hw.h1 hcc ha).1
    simp [Prog.ctxCallOn, hcc, Prog.counts, this]

theorem Prog.FwdInv.init (w : WalkFor) (tb ti : Nat) (S : List (Nat × Nat)) (iv orc : List Nat) :
    p.FwdInv w tb ti S (p.initSt iv orc) Ghost.init := by
  intro c _ _
  left
  simp [Ghost.init, Val.ok]

theorem Prog.FwdInv.exec (hwf : p.wfPlace = true) {w : WalkFor} {tb ti : Nat} {S : List (Nat × Nat)}
    (hw : p.WalkHyp w) (hc : p.Cert w tb ti S) {s : St} {g : Ghost} (hI : p.GInv s g)
    (hF : p.FwdInv w tb ti S s g) {blk : Block} {x : Nat} (hb : p.blocks[s.blk]? = some blk)
    (hx : blk.instrs[s.idx]? = some x) {log' : Log Val} (hlog : log' ∈ p.exec x s.log) :
    p.FwdInv w tb ti S { s with idx := s.idx + 1, log := log' } (p.ghostCall x log' g) := by
  intro c hcov hden
  obtain ⟨k, blk', hb', hik, hst, hps⟩ := hcov
  simp only at hb' hik hst hps
  rw [hb] at hb'
  cases hb'
  have hxu := hI.undef hwf hb hx
  have hnp := p.instr_not_phi hwf hb (List.mem_of_getElem? hx)
  have hden' : p.den g c = some w.a := by
    rw [← hden]
    symm
    apply p.den_of_org
    intro ψ edges hψ
    have : ψ ≠ x := by rintro rfl; exact hnp edges hψ
    exact p.ghostCall_org this log' g
  obtain ⟨o, ho, _⟩ := hc.out hst
  have hscan : p.scanDown w c blk.instrs k = p.scanDown w c blk.instrs (s.idx + 1) := p.scan_passes k hik hps
  cases hv : p.visit w c x with
  | abort =>
    exfalso
    have : p.scanDown w c blk.instrs k = .abort := by rw [hscan]; simp [Prog.scanDown, hx, hv]
    simp [Prog.itemOut, hb, this] at ho
  | on =>
    have hcov : p.Cov w tb ti S s.blk s.idx c := by
      refine ⟨k, blk, hb, by omega, hst, fun j y h1 h2 h3 => ?_⟩
      by_cases hj : j = s.idx
      · subst hj; rw [hx] at h3; cases h3; exact hv
      · exact hps j y (by omega) h2 h3
    obtain ⟨hnone, hxa⟩ := p.visit_on hv
    have hno : ∀ ei y fresh e, p.ops[x]? = some (.call ei (some y) fresh) → catalog[ei]? = some e →
        e.keepsEvent = true → e.effect = .setsSlot true → g.org y ≠ some w.a := by
      intro ei y fresh e hop he hk hs hya
      have hcc := p.ctxCallOf_of hop he
        (catalog_sets_ctxCall e (mem_catalog he) (Entry.keepsEvent_spec hk).1 hs)
      exact p.ctxCallOn_ne_none hw hcc (hI.orgSome y _ hya) hnone
    obtain ⟨hh, hcl⟩ := p.ghostCall_heap (Ne.symm hxa) log' g hno
    rw [hh, hcl]
    exact hF c hcov hden'
  | stop =>
    rcases p.visit_stop hv with hset | ⟨_, hxa, hin⟩
    · obtain ⟨rv, hcc, ha⟩ := p.ctxCallOn_set hset
      obtain ⟨hsrc, hmn⟩ := hw.h1 hcc ha
      obtain ⟨ei, e, hop, he, hrecv, hs⟩ := p.ctxCallOf_spec hcc
      obtain ⟨_, r, _, hr, _, _⟩ := p.exec_call hop hlog
      have hdr : Defined s.log rv := by simp [Defined, Prog.recvVal_some hr]
      have hk : e.keepsEvent = true := by simp [Entry.keepsEvent, hrecv, hs]
      cases hya : g.org rv with
      | none => rw [hI.orgNone rv hdr hya] at hmn; cases hmn
      | some o =>
        have := hI.orgSome rv o hya
        rw [hsrc, List.mem_singleton] at this
        subst this
        left
        have hg : (p.ghostCall x log' g).heap w.a = (e.results false (g.heap w.a)).getD (g.heap w.a) := by
          simp [Prog.ghostCall, hop, he, hk, hya, hs, upd]
        rw [hg]
        exact catalog_ctx_ok e (mem_catalog he) hrecv hs _ (Val.mem_all _)
    · subst hxa
      rcases p.ghostCall_self hI hxu log' with h | h
      · exact Or.inr ⟨hin, h⟩
      · left
        rw [h, hI.heapNil _ hxu]
        simp [Val.ok]

theorem Prog.ghostEnter_org_ne {bt : Block} {prev : Nat} {log : Log Val} {g : Ghost} {v : Nat}
    (hv : v ∉ bt.phis) : (p.ghostEnter bt prev log g).org v = g.org v := by
  simp [Prog.ghostEnter, hv]

/-- A Phi of a block that is entered is the event its edge is. -/
theorem Prog.ghostEnter_phi (hwf : p.wfPlace = true) {s : St} {g : Ghost} (hI : p.GInv s g)
    {blk bt : Block} {b' : Nat} (hb : p.blocks[s.blk]? = some blk) (hb' : b' ∈ blk.succs)
    (hbt : p.blocks[b']? = some bt) {φ a : Nat} (hφ : φ ∈ bt.phis)
    (h : (p.ghostEnter bt s.blk s.log g).org φ = some a) :
    ∃ e, p.phiEdge bt s.blk φ = some e ∧ Defined s.log e ∧ g.org e = some a := by
  have hlt : s.blk < b' := (p.wfPlace_block hwf hb).1 b' hb'
  have hdφ : p.defBlk φ = b' := (p.wfPlace_block hwf hbt).2.2.2.1 φ (List.mem_append_left _ hφ)
  have hnone : g.org φ = none := by
    cases ho : g.org φ with
    | none => rfl
    | some a' =>
      have := p.before_le (hI.before φ (hI.orgDef φ a' ho))
      omega
  unfold Prog.ghostEnter at h
  simp only [List.contains_iff_mem, hφ, ↓reduceIte] at h
  cases hc : p.phiEdge bt s.blk φ with
  | none => rw [hc] at h; simp only at h; rw [hnone] at h; cases h
  | some e =>
    rw [hc] at h
    simp only at h
    by_cases hd : (lookup s.log e).isSome
    · simp only [hd, ↓reduceIte] at h
      exact ⟨e, rfl, hd, h⟩
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
      rw [hnone] at h; cases h

theorem Prog.preds_of_succs (hwf : p.wfPlace = true) {b b' : Nat} {blk bt : Block} (hb : p.blocks[b]? = some blk)
    (hb' : b' ∈ blk.succs) (hbt : p.blocks[b']? = some bt) : b ∈ bt.preds := by
  have hm := p.wf_mem (p.wfPlace_wf hwf)
  unfold Prog.wfMem at hm
  simp only [Bool.and_eq_true] at hm
  have hlt : b < p.blocks.length := (List.getElem?_eq_some_iff.1 hb).1
  have := List.all_eq_true.1 hm.1.2 b (List.mem_range.2 hlt)
  simp only [hb, Option.all_some] at this
  have := List.all_eq_true.1 this b' hb'
  simp only [hbt, Option.any_some, List.contains_iff_mem] at this
  exact this

theorem Prog.FwdInv.enter (hwf : p.wfPlace = true) {w : WalkFor} {tb ti : Nat} {S : List (Nat × Nat)}
    (hw : p.WalkHyp w) (hc : p.Cert w tb ti S) {s : St} {g : Ghost} (hR : Reach p s) (hI : p.GInv s g)
    (hF : p.FwdInv w tb ti S s g) {blk bt : Block} {b' : Nat} (hb : p.blocks[s.blk]? = some blk)
    (hx : blk.instrs[s.idx]? = none) (hb' : b' ∈ blk.succs) (hbt : p.blocks[b']? = some bt) :
    p.FwdInv w tb ti S { s with blk := b', idx := 0, prev := s.blk, log := s.log ++ p.phiEntries bt s.blk s.log }
      (p.ghostEnter bt s.blk s.log g) := by
  intro c hcov hden
  obtain ⟨k, blk', hb'', hik, hst, hps⟩ := hcov
  simp only at hb'' hik hst hps
  rw [hbt] at hb''
  cases hb''
  have hI' := hI.enter hwf hb hb' hbt
  have hlt : s.blk < b' := (p.wfPlace_block hwf hb).1 b' hb'
  have hscan : p.scanDown w c bt.instrs k = .on := by
    rw [p.scan_passes k hik hps]; rfl
  obtain ⟨o, ho, hoS⟩ := hc.out hst
  rw [p.itemOut_on hbt hscan] at ho
  cases ho
  have hpred := p.preds_of_succs hwf hb hb' hbt
  have hj : bt.preds.idxOf s.blk < bt.preds.length := List.idxOf_lt_length_of_mem hpred
  have hjp : bt.preds[bt.preds.idxOf s.blk]? = some s.blk := by
    rw [List.getElem?_eq_getElem hj, List.getElem_idxOf]
  have hsidx : s.idx = blk.instrs.length := by
    obtain ⟨blk0, hb0, hle⟩ := hI.blk
    rw [hb] at hb0; cases hb0
    have := List.getElem?_eq_none_iff.1 hx
    omega
  have hcovS : ∀ c', (s.blk, c') ∈ S → p.Cov w tb ti S s.blk s.idx c' := by
    intro c' hm
    refine ⟨p.blockLen s.blk, blk, hb, by rw [p.blockLen_eq hb]; omega, Or.inr ⟨hm, rfl⟩, ?_⟩
    intro j y h1 _ h3
    have : blk.instrs[j]? = none := List.getElem?_eq_none_iff.2 (by omega)
    rw [this] at h3; cases h3
  -- The edge of a Phi of the block that the path takes.
  have hedge : ∀ φ edges, φ ∈ bt.phis → p.ops[φ]? = some (.phi edges) →
      (p.ghostEnter bt s.blk s.log g).org φ = some w.a →
      ∃ e, edges[bt.preds.idxOf s.blk]? = some e ∧ edges.getD (bt.preds.idxOf s.blk) c = e ∧
        Defined s.log e ∧ g.org e = some w.a := by
    intro φ edges hφ hop h
    obtain ⟨e, hpe, hd, he⟩ := p.ghostEnter_phi hwf hI hb hb' hbt hφ h
    have hpe' : edges[bt.preds.idxOf s.blk]? = some e := by simpa [Prog.phiEdge, hop] using hpe
    refine ⟨e, hpe', ?_, hd, he⟩
    rw [List.getD_eq_getElem?_getD, hpe']
    rfl
  by_cases hE : p.edgeCarries w bt (bt.preds.idxOf s.blk) c = true
  · have hmem : (s.blk, p.carriedInto bt (bt.preds.idxOf s.blk) c) ∈ S := by
      apply hoS
      refine List.mem_filterMap.2 ⟨bt.preds.idxOf s.blk, List.mem_range.2 hj, ?_⟩
      simp [hE, hjp]
    apply hF _ (hcovS _ hmem)
    unfold Prog.den at hden ⊢
    cases hψ : p.phiOf c with
    | none =>
      rw [hψ] at hden
      simp only [Prog.carriedInto, hψ]
      exact hden
    | some ψ =>
      rw [hψ] at hden
      simp only at hden
      by_cases hψp : ψ ∈ bt.phis
      · obtain ⟨_, edges, hop⟩ := p.phiOf_eq hψ
        obtain ⟨e, hge, _, hd, he⟩ := hedge ψ edges hψp hop hden
        have hci : p.carriedInto bt (bt.preds.idxOf s.blk) c = e := by
          simp [Prog.carriedInto, hψ, hψp, hop, hge]
        rw [hci]
        have := hI.agree e w.a he
        unfold Prog.den at this
        exact this
      · rw [p.ghostEnter_org_ne hψp] at hden
        have hci : p.carriedInto bt (bt.preds.idxOf s.blk) c = c := by
          simp [Prog.carriedInto, hψ, hψp]
        rw [hci, hψ]
        exact hden
  · -- The path does not take the edge: a Phi of the block that the value is
    -- takes nil there, or another event, or one with context of its own.
    unfold Prog.edgeCarries at hE
    simp only [Bool.not_eq_true, List.all_eq_false] at hE
    obtain ⟨φ, hφ, hbad⟩ := hE
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false', List.contains_iff_mem] at hbad
    obtain ⟨hreach, hbad⟩ := hbad
    obtain ⟨edges, hop, _⟩ := (p.wfPlace_block hwf hbt).2.2.2.2.1 φ hφ
    rw [hop] at hbad
    simp only at hbad
    -- The value is the Phi.
    obtain ⟨u, hu, hst'⟩ := closeIter_steps _ hreach
    rw [List.mem_singleton] at hu
    subst hu
    have hdφ : p.defBlk φ = b' := (p.wfPlace_block hwf hbt).2.2.2.1 φ (List.mem_append_left _ hφ)
    have hψ : p.phiOf u = some φ := by
      rcases p.steps_split hwf hst' with hch | ⟨edges', e', ho', he', _, hs'⟩
      · exact p.phiOf_of_phi (hch.originOf_eq (p.sameRecv_phi hop) _ (p.originOf_terminal hwf u)) hop
      · exfalso
        have hψ' := p.phiOf_of_phi rfl ho'
        unfold Prog.den at hden
        rw [hψ'] at hden
        simp only at hden
        have h1 := p.before_le (hI'.before _ (hI'.orgDef _ _ hden))
        have h2 := p.steps_defBlk hwf hs'
        have h3 := p.defBlk_edge_lt hwf ho' he'
        simp only at h1
        omega
    unfold Prog.den at hden
    rw [hψ] at hden
    simp only at hden
    obtain ⟨e, hget, _, hd, he⟩ := hedge φ edges hφ hop hden
    rw [hget] at hbad
    simp only at hbad
    have hsa := hI.orgSome e w.a he
    have hem : e ∈ edges := List.mem_of_getElem? hget
    have hbad' : p.isNil e = true ∨ p.isOther w e = true := by
      cases h1 : p.isNil e <;> cases h2 : p.isOther w e <;> simp_all
    rcases hbad' with hnil | hoth
    · rw [p.sources_nil hnil] at hsa; cases hsa
    · dsimp only [Prog.isOther] at hoth
      split at hoth
      · cases hoth
      · simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
          List.isEmpty_eq_false_iff] at hoth
        have hhas : w.hasCtx e = true := by
          rcases hoth with ⟨_, h⟩ | h
          · exact absurd hsa (by simpa using h)
          · exact h
        have hv := hw.hasCtx e hhas
        have hclean : g.clean w.a = true := by
          cases hcl : g.clean w.a with
          | true => rfl
          | false =>
            obtain ⟨x, y, hxy, hay⟩ := hI.clean w.a hcl
            exact absurd hay (hw.h3 hop hem hsa hv hxy)
        obtain ⟨uv, huv⟩ := Option.isSome_iff_exists.1 hd
        left
        exact hI.mono e w.a uv hclean he huv (silent_sound p (p.wfPlace_wf hwf) hv s hR uv huv)

theorem GReach.fwd {p : Prog} (hwf : p.wfPlace = true) {w : WalkFor} {tb ti : Nat} {S : List (Nat × Nat)}
    (hw : p.WalkHyp w) (hc : p.Cert w tb ti S) {s : St} {g : Ghost} (h : GReach p s g) :
    p.FwdInv w tb ti S s g := by
  induction h with
  | init iv orc => exact Prog.FwdInv.init w tb ti S iv orc
  | @step s t g hs ht ih =>
    have hI := hs.ginv hwf
    obtain ⟨blk, hb, _⟩ := hI.blk
    cases hx : blk.instrs[s.idx]? with
    | some x =>
      obtain ⟨log', hlog, rfl⟩ := p.step_instr hwf hb hx ht
      rw [p.gstep_instr hb hx]
      exact ih.exec hwf hw hc hI hb hx hlog
    | none =>
      obtain ⟨b', bt, hb', hbt, rfl⟩ := p.step_end hwf hb hx hI.ret ht
      rw [p.gstep_end hb hx hbt]
      exact ih.enter hwf hw hc hs.reach hI hb hx hb' hbt

end fwd

/-! ## The theorem -/

theorem Prog.hasCtxTable_yes {p : Prog} {v : Nat} (h : p.hasCtxTable v = true) : p.verdictAt v = yes := by
  unfold Prog.hasCtxTable at h
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map] at h
  cases hv : (List.range p.ops.length)[v]? with
  | none => simp [hv] at h
  | some v' =>
    rw [hv] at h
    have := (List.getElem?_eq_some_iff.1 hv)
    obtain ⟨_, hvv⟩ := this
    simp only [List.getElem_range] at hvv
    subst hvv
    simpa using h

/-- **The answer at a point is right for the event there.** When
`Prog.silentAtPoint r b k` holds, every run that gets to the point before the
`k`th instruction of block `b` has, for the event that `r` is, a state with
context, or `r` is a nil event: the state after every call that ran on the
event before the point, wherever it was read from (`Ghost.logged`).

The point need not be the place of a call on `r`. `inPlace_sound` takes it at
the terminator, and `deferred_sound` at each return. -/
theorem inPlace_sound_at (p : Prog) (hwf : p.wfPlace = true) {r b k : Nat}
    (hyp : ∀ a ∈ p.sources r, p.inPlaceHyp a = true) (h : p.silentAtPoint r b k = true) :
    ∀ s g, GReach p s g → s.blk = b → s.idx = k → (g.logged r).ok Sources.all := by
  intro s g hR hb hk
  subst hb hk
  have hI := hR.ginv hwf
  unfold Ghost.logged
  cases hra : g.org r with
  | none => simp [Val.ok]
  | some a =>
    simp only
    have has := hI.orgSome r a hra
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (hI.orgDef r a hra)
    have hend : p.verdictAt r = yes → g.clean a = true → (g.heap a).ok Sources.all := fun hv hc =>
      hI.mono r a u hc hra hu (silent_sound p (p.wfPlace_wf hwf) hv s hR.reach u hu)
    unfold Prog.silentAtPoint at h
    simp only at h
    split at h
    · rename_i hcond
      apply hend (by simpa using h)
      cases hcl : g.clean a with
      | true => rfl
      | false =>
        exfalso
        obtain ⟨x, y, hxy, _⟩ := hI.clean a hcl
        obtain ⟨ei, e, hop, _, _, _⟩ := p.ctxCallOf_spec hxy
        have hx : x ∈ p.ctxCalls := List.mem_filter.2 ⟨List.mem_range.2 (p.lt_of_ops hop), by simp [hxy]⟩
        simp only [Bool.or_eq_true, List.isEmpty_iff, Bool.and_eq_true, Bool.not_eq_true',
          List.any_eq_false] at hcond
        rcases hcond with hcond | ⟨_, hcond⟩
        · rw [hcond] at hx; cases hx
        · exact hcond x hx (by simp [hxy])
    · split at h
      · rename_i hemp
        rw [List.isEmpty_iff] at hemp
        rw [hemp] at has
        cases has
      · simp only [Bool.and_eq_true, List.all_eq_true] at h
        have hg := h.2 a has
        let w : WalkFor := ⟨r, a, p.verdictAt r == yes, p.hasCtxTable⟩
        have hc := p.cert_of_walkGood (w := w) hg
        have hw : p.WalkHyp w :=
          { hasCtx := fun v hv => p.hasCtxTable_yes hv
            origin := (List.mem_filter.1 has).2
            hyp := hyp a has }
        have hF := hR.fwd hwf hw hc
        obtain ⟨blk, hb, _⟩ := hI.blk
        have hcov : p.Cov w s.blk s.idx (p.walkSet w s.blk s.idx) s.blk s.idx r :=
          ⟨s.idx, blk, hb, Nat.le_refl _, Or.inl ⟨rfl, rfl, rfl⟩, fun j _ h1 h2 _ => absurd h2 (by omega)⟩
        rcases hF r hcov (hI.agree r a hra) with hok | ⟨hin, hcl⟩
        · exact hok
        · exact hend (by simpa [w] using hin) hcl

/-- **A silent answer for `Ctx` in place is right.** When the analyzer is silent
for the terminator `t` (`Prog.silentAt`), every run that gets to `t` logs an
event that has context, or a nil event: the state of the event that the
receiver `r` is, which `Ctx` calls change in place (`Ghost.logged`).

The program is one of nil events, calls and Phis, with no loop
(`Prog.wfPlace`), and the events the receiver can be meet the hypotheses of
#416 and #414 (`Prog.inPlaceHyp`). `InPlaceCosts.lean` has, for each
hypothesis and for the loops, a program where the analyzer is silent and a
run logs an event with no context. -/
theorem inPlace_sound (p : Prog) (hwf : p.wfPlace = true) {t r : Nat} (hr : p.termRecv t = some r)
    (hyp : ∀ a ∈ p.sources r, p.inPlaceHyp a = true) (h : p.silentAt t = true) :
    ∀ s g, GReach p s g → p.pointOf t = some (s.blk, s.idx) → (g.logged r).ok Sources.all := by
  intro s g hR hpt
  unfold Prog.silentAt at h
  rw [hr, hpt] at h
  exact inPlace_sound_at p hwf hyp h s g hR rfl rfl

end ZerologLintCtx
