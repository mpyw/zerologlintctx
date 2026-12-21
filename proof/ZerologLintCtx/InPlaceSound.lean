import ZerologLintCtx.InPlaceInv

/-!
# A silent answer for `Ctx` in place is right

`InPlaceGhost.lean` has the run with the events beside it (`GReach`), and the
programs the theorem is for (`Prog.wfPlace`). This file proves
`inPlace_sound`: when the analyzer's walk is silent for a terminator, every
run that gets to it logs an event that has context, or a nil event.

Two invariants hold on every run.

* `GInv` (`InPlaceInv.lean`): what the ghost says of each value agrees with
  the program.
* `FwdInv`: at each point that the walk gets to with a value that is the
  origin `a`, the event `a` has context, or the chain has it and no fresh `Ctx`
  call has run on `a`. The walk goes back, and this goes forward: a step that
  the walk passes over does not take the context of `a` away, one where it
  stops sets the context of `a`, or makes `a`, and one where it ends not good
  does not occur.
-/

namespace ZerologLintCtx

open Verdict

/-! ## The walk, forward -/

section walk

variable {p : Prog}

/-- What `Prog.walkGood` gives: the blocks the walk enters, each with what the
path carries, which every path from the start and from each of them stays
in. Each block leads to the block `bt` of the start. -/
structure Prog.Cert (p : Prog) (w : WalkFor) (bt it : Nat) (S : List (Nat × Nat)) : Prop where
  start : ∃ S0, p.itemOut w bt it w.r = some S0 ∧ ∀ q ∈ S0, q ∈ S
  closed : ∀ q ∈ S, ∃ o, p.itemOut w q.1 (p.blockLen q.1) q.2 = some o ∧ ∀ q' ∈ o, q' ∈ S
  leads : ∀ q ∈ S, ∃ c ∈ p.succsOf q.1, Steps p.succsOf c bt

/-- The walk goes on into a block before the one it is in. -/
theorem Prog.itemOut_pred {w : WalkFor} {b k c : Nat} {o : List (Nat × Nat)} (h : p.itemOut w b k c = some o)
    {q : Nat × Nat} (hq : q ∈ o) : ∃ blk, p.blocks[b]? = some blk ∧ q.1 ∈ blk.preds := by
  unfold Prog.itemOut at h
  cases hb : p.blocks[b]? with
  | none =>
    rw [hb] at h
    cases h
    cases hq
  | some blk =>
    rw [hb] at h
    simp only at h
    split at h
    · cases h
    · cases h
      cases hq
    · cases h
      obtain ⟨j, _, hj⟩ := List.mem_filterMap.1 hq
      split at hj
      · obtain ⟨q', hq', rfl⟩ := Option.map_eq_some_iff.1 hj
        exact ⟨blk, rfl, List.mem_of_getElem? hq'⟩
      · cases hj

theorem Prog.cert_of_walkGood (hwf : p.wfPlace = true) {w : WalkFor} {bt it : Nat}
    (h : p.walkGood w bt it = true) : ∃ S, p.Cert w bt it S := by
  unfold Prog.walkGood at h
  cases h0 : p.itemOut w bt it w.r with
  | none => simp [h0] at h
  | some S0 =>
    simp only [h0, Bool.and_eq_true, List.all_eq_true] at h
    have hclosed : ∀ q ∈ p.walkSet w bt it,
        ∃ o, p.itemOut w q.1 (p.blockLen q.1) q.2 = some o ∧ ∀ q' ∈ o, q' ∈ p.walkSet w bt it := by
      intro q hq
      have := h.2 q hq
      cases ho : p.itemOut w q.1 (p.blockLen q.1) q.2 with
      | none => simp [ho] at this
      | some o =>
        simp only [ho, List.all_eq_true, decide_eq_true_eq] at this
        exact ⟨o, rfl, this⟩
    -- Each block the walk enters from `b`, which is `bt` or leads to it, leads to `bt`.
    have hpred : ∀ {b k c : Nat} {o : List (Nat × Nat)}, p.itemOut w b k c = some o →
        Steps p.succsOf b bt → ∀ q ∈ o, (p.following q.1).contains bt = true := by
      intro b k c o ho hs q hq
      obtain ⟨blk, hb, hqp⟩ := p.itemOut_pred ho hq
      exact List.contains_iff_mem.2 (p.mem_following hwf (p.wfPlace_pred hwf hb hqp) hs)
    refine ⟨(p.walkSet w bt it).filter fun q => (p.following q.1).contains bt, ⟨S0, h0, ?_⟩, ?_, ?_⟩
    · intro q hq
      exact List.mem_filter.2 ⟨by simpa using h.1 q hq, hpred h0 (Steps.refl _) q hq⟩
    · intro q hq
      obtain ⟨hqS, hqf⟩ := List.mem_filter.1 hq
      obtain ⟨o, ho, hoS⟩ := hclosed q hqS
      obtain ⟨d, hd, hds⟩ := p.following_steps (List.contains_iff_mem.1 hqf)
      exact ⟨o, ho, fun q' hq' =>
        List.mem_filter.2 ⟨hoS q' hq', hpred ho ((Steps.single hd).trans hds) q' hq'⟩⟩
    · intro q hq
      exact p.following_steps (List.contains_iff_mem.1 (List.mem_filter.1 hq).2)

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

/-- What the theorem asks of the walk from the point before the `it`th
instruction of block `bt`: the analyzer's `hasCtx`, an origin, and whether a
fresh `Ctx` call can run on it before the point. -/
structure Prog.WalkHyp (p : Prog) (w : WalkFor) (bt it : Nat) : Prop where
  hasCtx : ∀ v, w.hasCtx v = true → p.verdictAt v = yes
  origin : p.isOrigin w.a = true
  fresh : w.fresh = p.freshCanRun w.a bt it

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

/-- A `Ctx` call where the walk stops runs on the origin on every run: on it
alone, never nil or not nil by a nil check there, or on a Phi with the same
root as the Phi that the path carries, or a value of its chain. -/
theorem Prog.ctxCallOn_set {w : WalkFor} {x c : Nat} (h : p.ctxCallOn w x c = .set) :
    ∃ rv, p.ctxCallOf x = some (rv, false) ∧
      ((p.sources rv = [w.a] ∧ (p.mayNil rv = false ∨ p.nonNilAt rv (p.defBlk x) = true)) ∨
        ∃ φ ψ, p.phiOf c = some φ ∧ p.phiOf rv = some ψ ∧ p.rootOf φ = p.rootOf ψ) := by
  unfold Prog.ctxCallOn at h
  split at h
  · split at h <;> cases h
  · rename_i rv hcc
    split at h
    · rename_i hcnt
      refine ⟨rv, hcc, ?_⟩
      unfold Prog.counts at hcnt
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcnt
      rcases hcnt.2 with ⟨h1, h2⟩ | he
      · exact Or.inl ⟨h1, by simpa [Bool.or_eq_true, Bool.not_eq_true'] using h2⟩
      · right
        cases hφ : p.phiOf c with
        | none => simp [hφ] at he
        | some φ =>
          cases hψ : p.phiOf rv with
          | none => simp [hφ, hψ] at he
          | some ψ =>
            simp only [hφ, hψ, beq_iff_eq] at he
            exact ⟨φ, ψ, rfl, rfl, he⟩
    · cases h
  · cases h

/-- A `Ctx` call given a fresh context that can run on the origin is one the
walk does not pass over. -/
theorem Prog.ctxCallOn_fresh {w : WalkFor} {x y c : Nat} (hcc : p.ctxCallOf x = some (y, true))
    (ha : w.a ∈ p.sources y) : p.ctxCallOn w x c = .fresh := by
  simp [Prog.ctxCallOn, hcc, ha]

/-- No `Ctx` call given a fresh context can run on `a` before the point: the
point cannot run after one that can run on `a`. -/
theorem Prog.not_freshCanRun {a bt it : Nat} (h : p.freshCanRun a bt it = false) {x y fb j : Nat}
    {blk : Block} (hcc : p.ctxCallOf x = some (y, true)) (ha : a ∈ p.sources y)
    (hb : p.blocks[fb]? = some blk) (hx : blk.instrs[j]? = some x) : p.afterPt (fb, j) bt it = false := by
  unfold Prog.freshCanRun at h
  have hfb : fb < p.blocks.length := (List.getElem?_eq_some_iff.1 hb).1
  have hj : j < blk.instrs.length := (List.getElem?_eq_some_iff.1 hx).1
  have h1 := List.any_eq_false.1 h fb (List.mem_range.2 hfb)
  rw [hb] at h1
  have h2 := List.any_eq_false.1 (Bool.eq_false_iff.2 h1) j (List.mem_range.2 hj)
  rw [hx] at h2
  simp only [hcc] at h2
  cases hpt : p.afterPt (fb, j) bt it
  · rfl
  · simp [ha, hpt] at h2

theorem Prog.FwdInv.init (w : WalkFor) (tb ti : Nat) (S : List (Nat × Nat)) (iv orc : List Nat) :
    p.FwdInv w tb ti S (p.initSt iv orc) Ghost.init := by
  intro c _ _
  left
  simp [Ghost.init, Val.ok]

theorem Prog.FwdInv.exec (hwf : p.wfPlace = true) {w : WalkFor} {tb ti : Nat} {S : List (Nat × Nat)}
    (hc : p.Cert w tb ti S) {s : St} {g : Ghost} (hI : p.GInv s g)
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
    -- A `Ctx` call given the context in scope that the walk passes over may
    -- run on the origin: it sets its context.
    by_cases hset : ∃ ei y e, p.ops[x]? = some (.call ei (some y) false) ∧ catalog[ei]? = some e ∧
        e.keepsEvent = true ∧ e.effect = .setsSlot true ∧ g.org y = some w.a
    · obtain ⟨ei, y, e, hop, he, hk, hs, hya⟩ := hset
      left
      have hg : (p.ghostCall x log' g).heap w.a = (e.results false (g.heap w.a)).getD (g.heap w.a) := by
        simp [Prog.ghostCall, hop, he, hk, hya, hs, upd]
      rw [hg]
      exact catalog_ctx_ok e (mem_catalog he) (Entry.keepsEvent_spec hk).1 hs _ (Val.mem_all _)
    · have hno : ∀ ei y fresh e, p.ops[x]? = some (.call ei (some y) fresh) → catalog[ei]? = some e →
          e.keepsEvent = true → e.effect = .setsSlot true → g.org y ≠ some w.a := by
        intro ei y fresh e hop he hk hs hya
        cases fresh with
        | false => exact hset ⟨ei, y, e, hop, he, hk, hs, hya⟩
        | true =>
          have hcc := p.ctxCallOf_of hop he
            (catalog_sets_ctxCall e (mem_catalog he) (Entry.keepsEvent_spec hk).1 hs)
          have := p.ctxCallOn_fresh (c := c) hcc (hI.orgSome y _ hya)
          rw [hnone] at this
          cases this
      obtain ⟨hh, hcl⟩ := p.ghostCall_heap (Ne.symm hxa) log' g hno
      rw [hh, hcl]
      exact hF c hcov hden'
  | stop =>
    rcases p.visit_stop hv with hset | ⟨_, hxa, hin⟩
    · obtain ⟨rv, hcc, hcase⟩ := p.ctxCallOn_set hset
      obtain ⟨ei, e, hop, he, hrecv, hs⟩ := p.ctxCallOf_spec hcc
      obtain ⟨_, r, _, hr, _, _⟩ := p.exec_call hop hlog
      have hdr : Defined s.log rv := by simp [Defined, Prog.recvVal_some hr]
      have hk : e.keepsEvent = true := by simp [Entry.keepsEvent, hrecv, hs]
      -- The receiver is the origin on this run.
      have hya : g.org rv = some w.a := by
        rcases hcase with ⟨hsrc, hmn⟩ | hphi
        · cases hya : g.org rv with
          | none =>
            rcases hmn with hmn | hnn
            · rw [hI.orgNone rv hdr hya] at hmn; cases hmn
            · -- A nil check rules nil out where the call is, so the receiver is
              -- an event.
              have hxb : p.defBlk x = s.blk :=
                (p.wfPlace_block hwf hb).2.2.2.1 x (List.mem_append_right _ (List.mem_of_getElem? hx))
              rw [hxb] at hnn
              obtain ⟨u, hu, hne⟩ := hI.guard rv hnn
              rw [hI.orgNil rv hdr hya] at hu
              cases hu
              exact absurd rfl hne
          | some o =>
            have := hI.orgSome rv o hya
            rw [hsrc, List.mem_singleton] at this
            rw [this]
        · -- The two Phis have one root, so they are the same event (#448).
          obtain ⟨φ, ψ, hcφ, hrψ, hroot⟩ := hphi
          have hφa : g.org φ = some w.a := by simpa [Prog.den, hcφ] using hden'
          obtain ⟨_, eφ, hopφ⟩ := p.phiOf_eq hcφ
          have h1 := hI.org_rootOf (hI.orgDef φ _ hφa) (p.phiOf_phi hopφ)
          have h2 := hI.org_rootOf hdr hrψ
          have hψa : g.org ψ = some w.a := by rw [h2, ← hroot, ← h1, hφa]
          cases hya : g.org rv with
          | none => rw [hI.phiNone rv ψ hdr hya hrψ] at hψa; cases hψa
          | some o =>
            have := hI.agree rv o hya
            simp only [Prog.den, hrψ] at this
            rw [this] at hψa
            exact hψa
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
    (hw : p.WalkHyp w tb ti) (hc : p.Cert w tb ti S) {s : St} {g : Ghost} (hR : Reach p s) (hI : p.GInv s g)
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
  · -- The path does not take the edge: the Phi of the block that the value is
    -- takes nil there, or another event, or one with context of its own.
    unfold Prog.edgeCarries at hE
    simp only [Bool.not_eq_true, List.all_eq_false] at hE
    obtain ⟨φ, hφ, hbad⟩ := hE
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hbad
    obtain ⟨hψ, hbad⟩ := hbad
    obtain ⟨edges, hop, _⟩ := (p.wfPlace_block hwf hbt).2.2.2.2.1 φ hφ
    rw [hop] at hbad
    simp only at hbad
    unfold Prog.den at hden
    rw [hψ] at hden
    simp only at hden
    obtain ⟨e, hget, _, hd, he⟩ := hedge φ edges hφ hop hden
    rw [hget] at hbad
    simp only at hbad
    have hsa := hI.orgSome e w.a he
    have hbad' : p.isNil e = true ∨ p.isOther w e = true := by
      cases h1 : p.isNil e <;> cases h2 : p.isOther w e <;> simp_all
    rcases hbad' with hnil | hoth
    · rw [p.sources_nil hnil] at hsa; cases hsa
    · dsimp only [Prog.isOther] at hoth
      split at hoth
      · cases hoth
      · simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
          List.isEmpty_eq_false_iff] at hoth
        obtain ⟨hhas, hnf⟩ : w.hasCtx e = true ∧ w.fresh = false := by
          rcases hoth with ⟨_, h⟩ | h
          · exact absurd hsa (by simpa using h)
          · exact h
        have hv := hw.hasCtx e hhas
        -- A fresh `Ctx` call that ran on the origin can run before the point
        -- of the walk: the run went from it to this block, and this block
        -- leads to the point.
        have hclean : g.clean w.a = true := by
          cases hcl : g.clean w.a with
          | true => rfl
          | false =>
            exfalso
            obtain ⟨x, y, fb, j, fblk, hxy, hay, hfb, hfx, hup⟩ := hI.clean w.a hcl
            obtain ⟨c0, hc0, hs0⟩ := hup.enter (p.mem_succsOf hb hb')
            have hlead : ∃ c ∈ p.succsOf fb, Steps p.succsOf c tb := by
              rcases hst with ⟨rfl, -, -⟩ | ⟨hm, -⟩
              · exact ⟨c0, hc0, hs0⟩
              · obtain ⟨d, hd, hds⟩ := hc.leads _ hm
                exact ⟨c0, hc0, (hs0.trans (Steps.single hd)).trans hds⟩
            obtain ⟨c1, hc1, hs1⟩ := hlead
            have ht := p.afterPt_of_steps hwf (m := (fb, j)) (i := ti) hc1 hs1
            rw [p.not_freshCanRun (hw.fresh ▸ hnf) hxy hay hfb hfx] at ht
            cases ht
        obtain ⟨uv, huv⟩ := Option.isSome_iff_exists.1 hd
        left
        exact hI.mono e w.a uv hclean he huv (silent_sound p (p.wfPlace_wf hwf) hv s hR uv huv)

theorem GReach.fwd {p : Prog} (hwf : p.wfPlace = true) {w : WalkFor} {tb ti : Nat} {S : List (Nat × Nat)}
    (hw : p.WalkHyp w tb ti) (hc : p.Cert w tb ti S) {s : St} {g : Ghost} (h : GReach p s g) :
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
      exact ih.exec hwf hc hI hb hx hlog
    | none =>
      obtain ⟨b', bt, hb', hbt, _, rfl⟩ := p.step_end hwf hb hx hI.ret ht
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
    (h : p.silentAtPoint r b k = true) :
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
        obtain ⟨x, y, _, _, _, hxy, _⟩ := hI.clean a hcl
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
        let w : WalkFor := ⟨r, a, p.verdictAt r == yes, p.hasCtxTable, p.freshCanRun a s.blk s.idx⟩
        obtain ⟨S, hc⟩ := p.cert_of_walkGood hwf (w := w) hg
        have hw : p.WalkHyp w s.blk s.idx :=
          { hasCtx := fun v hv => p.hasCtxTable_yes hv
            origin := (List.mem_filter.1 has).2
            fresh := rfl }
        have hF := hR.fwd hwf hw hc
        obtain ⟨blk, hb, _⟩ := hI.blk
        have hcov : p.Cov w s.blk s.idx S s.blk s.idx r :=
          ⟨s.idx, blk, hb, Nat.le_refl _, Or.inl ⟨rfl, rfl, rfl⟩, fun j _ h1 h2 _ => absurd h2 (by omega)⟩
        rcases hF r hcov (hI.agree r a hra) with hok | ⟨hin, hcl⟩
        · exact hok
        · exact hend (by simpa [w] using hin) hcl

/-- **A silent answer for `Ctx` in place is right.** When the analyzer is silent
for the terminator `t` (`Prog.silentAt`), every run that gets to `t` logs an
event that has context, or a nil event: the state of the event that the
receiver `r` is, which `Ctx` calls change in place (`Ghost.logged`).

The program is one of nil events, calls and Phis, with no loop
(`Prog.wfPlace`). The walk asks of each `Ctx` call what the run needs, so
nothing is asked of the events. `InPlaceCosts.lean` has the programs that
#414, #416 and #423 found, which the analyzer now reports. -/
theorem inPlace_sound (p : Prog) (hwf : p.wfPlace = true) {t r : Nat} (hr : p.termRecv t = some r)
    (h : p.silentAt t = true) :
    ∀ s g, GReach p s g → p.pointOf t = some (s.blk, s.idx) → (g.logged r).ok Sources.all := by
  intro s g hR hpt
  unfold Prog.silentAt at h
  rw [hr, hpt] at h
  exact inPlace_sound_at p hwf h s g hR rfl rfl

end ZerologLintCtx
