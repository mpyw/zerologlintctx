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
  call has run on `a`, or the path remembers a value that is `a`, which a
  `Ctx` call given the context in scope runs on later (#467). The walk goes
  back, and this goes forward: a step that the walk passes over does not take
  the context of `a` away, unless it is a fresh call on the value the path
  remembers, one where it stops sets the context of `a`, or makes `a`, and one
  where it ends not good does not occur.
-/

namespace ZerologLintCtx

open Verdict

/-! ## The walk, forward -/

section walk

variable {p : Prog}

/-- What `Prog.walkGood` gives: the blocks the walk enters, each with what the
path carries and remembers, which every path from the start and from each of
them stays in. Each block leads to the block `bt` of the start. -/
structure Prog.Cert (p : Prog) (w : WalkFor) (bt it : Nat) (S : List (Nat × (Nat × Option Nat))) : Prop where
  start : ∃ S0, p.itemOut w bt it (w.r, none) = some S0 ∧ ∀ q ∈ S0, q ∈ S
  closed : ∀ q ∈ S, ∃ o, p.itemOut w q.1 (p.blockLen q.1) q.2 = some o ∧ ∀ q' ∈ o, q' ∈ S
  leads : ∀ q ∈ S, ∃ c ∈ p.succsOf q.1, Steps p.succsOf c bt

/-- The walk goes on into a block before the one it is in. -/
theorem Prog.itemOut_pred {w : WalkFor} {b k : Nat} {cm : Nat × Option Nat} {o : List (Nat × (Nat × Option Nat))}
    (h : p.itemOut w b k cm = some o) {q : Nat × (Nat × Option Nat)} (hq : q ∈ o) :
    ∃ blk, p.blocks[b]? = some blk ∧ q.1 ∈ blk.preds := by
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
  cases h0 : p.itemOut w bt it (w.r, none) with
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
    have hpred : ∀ {b k : Nat} {cm : Nat × Option Nat} {o : List (Nat × (Nat × Option Nat))},
        p.itemOut w b k cm = some o →
        Steps p.succsOf b bt → ∀ q ∈ o, (p.following q.1).contains bt = true := by
      intro b k cm o ho hs q hq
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

/-- Where a path of the walk starts going back in a block: the terminator,
remembering nothing, or the end of a block it enters. -/
def Prog.Start (p : Prog) (w : WalkFor) (bt it : Nat) (S : List (Nat × (Nat × Option Nat))) (b k : Nat)
    (cm : Nat × Option Nat) : Prop :=
  (b = bt ∧ k = it ∧ cm = (w.r, none)) ∨ ((b, cm) ∈ S ∧ k = p.blockLen b)

/-- The path that carries `c`, going back from the point before the `k`th
instruction of `instrs` and remembering `m` there, goes on past each
instruction down to the point before the `i`th: what it remembers there, or
`none` when it does not get there. -/
def Prog.passTo (p : Prog) (w : WalkFor) (c : Nat) (instrs : List Nat) (i : Nat) :
    Nat → Option Nat → Option (Option Nat)
  | 0, m => if i = 0 then some m else none
  | k + 1, m =>
    if i = k + 1 then some m
    else
      match instrs[k]? with
      | some x => if p.visit w c m x = .on then p.passTo w c instrs i k (p.setPast m x) else none
      | none => p.passTo w c instrs i k m

/-- A path of the walk gets to the point before the `i`th instruction of `b`,
carrying `cm.1` and remembering `cm.2`. -/
def Prog.Cov (p : Prog) (w : WalkFor) (bt it : Nat) (S : List (Nat × (Nat × Option Nat))) (b i : Nat)
    (cm : Nat × Option Nat) : Prop :=
  ∃ k blk m0, p.blocks[b]? = some blk ∧ p.Start w bt it S b k (cm.1, m0) ∧
    p.passTo w cm.1 blk.instrs i k m0 = some cm.2

theorem Prog.Cert.out {w : WalkFor} {bt it : Nat} {S : List (Nat × (Nat × Option Nat))} (hc : p.Cert w bt it S)
    {b k : Nat} {cm : Nat × Option Nat} (h : p.Start w bt it S b k cm) :
    ∃ o, p.itemOut w b k cm = some o ∧ ∀ q ∈ o, q ∈ S := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨hm, rfl⟩
  · exact hc.start
  · exact hc.closed _ hm

theorem Prog.passTo_refl {w : WalkFor} {c : Nat} {instrs : List Nat} :
    ∀ k m, p.passTo w c instrs k k m = some m
  | 0, _ => by simp [Prog.passTo]
  | _ + 1, _ => by simp [Prog.passTo]

theorem Prog.passTo_le {w : WalkFor} {c : Nat} {instrs : List Nat} {i : Nat} :
    ∀ k m0 m, p.passTo w c instrs i k m0 = some m → i ≤ k
  | 0, m0, m, h => by
    simp only [Prog.passTo] at h
    split at h
    · omega
    · cases h
  | k + 1, m0, m, h => by
    simp only [Prog.passTo] at h
    split at h
    · omega
    · split at h
      · split at h
        · have := Prog.passTo_le k _ m h; omega
        · cases h
      · have := Prog.passTo_le k _ m h; omega

theorem Prog.scan_passes {w : WalkFor} {c : Nat} {instrs : List Nat} {i : Nat} :
    ∀ k m0 m, p.passTo w c instrs i k m0 = some m → p.scanDown w c instrs k m0 = p.scanDown w c instrs i m
  | 0, m0, m, h => by
    simp only [Prog.passTo] at h
    split at h
    · cases h; subst i; rfl
    · cases h
  | k + 1, m0, m, h => by
    simp only [Prog.passTo] at h
    split at h
    · cases h; subst i; rfl
    · split at h
      · rename_i x hx
        split at h
        · rename_i hv
          rw [← Prog.scan_passes k _ m h]
          simp [Prog.scanDown, hx, hv]
        · cases h
      · rename_i hx
        rw [← Prog.scan_passes k _ m h]
        simp [Prog.scanDown, hx]

/-- A path that goes on past the `i`th instruction gets to the point before
it, remembering what `Prog.setPast` says. -/
theorem Prog.passTo_step {w : WalkFor} {c : Nat} {instrs : List Nat} {i x : Nat}
    (hx : instrs[i]? = some x) :
    ∀ k m0 m, p.passTo w c instrs (i + 1) k m0 = some m → p.visit w c m x = .on →
      p.passTo w c instrs i k m0 = some (p.setPast m x)
  | 0, m0, m, h, _ => by simp [Prog.passTo] at h
  | k + 1, m0, m, h, hv => by
    have hle := Prog.passTo_le (k + 1) m0 m h
    by_cases hik : i = k
    · subst hik
      simp only [Prog.passTo, ↓reduceIte] at h
      cases h
      simp [Prog.passTo, hx, hv, Prog.passTo_refl]
    · have hne : i + 1 ≠ k + 1 := by omega
      simp only [Prog.passTo, hne, ↓reduceIte] at h
      have hne' : i ≠ k + 1 := by omega
      simp only [Prog.passTo, hne', ↓reduceIte]
      split at h
      · split at h
        · rename_i hvy
          simp only [hvy, ↓reduceIte]
          exact Prog.passTo_step hx k _ m h hv
        · cases h
      · exact Prog.passTo_step hx k _ m h hv

theorem Prog.blockLen_eq {b : Nat} {blk : Block} (hb : p.blocks[b]? = some blk) : p.blockLen b = blk.instrs.length := by
  simp [Prog.blockLen, hb]

/-- A path that has got to the top of a block goes on into each block before
it that it carries the origin into. -/
theorem Prog.itemOut_on {w : WalkFor} {b k : Nat} {cm : Nat × Option Nat} {blk : Block} {m : Option Nat}
    (hb : p.blocks[b]? = some blk) (hs : p.scanDown w cm.1 blk.instrs k cm.2 = (.on, m)) :
    p.itemOut w b k cm = some ((List.range blk.preds.length).filterMap fun j =>
        if p.edgeCarries w blk j cm.1 then
          (blk.preds[j]?).map fun q => (q, (p.carriedInto blk j cm.1, blk.clearSet m))
        else none) := by
  simp [Prog.itemOut, hb, hs]

/-- What a run keeps for the walk: at a point a path gets to, carrying a value
whose event is the origin, the origin has context, or the chain has it and no
`Ctx` call given a fresh context has run on the origin, or the path remembers
a value that is the origin: a `Ctx` call given the context in scope runs on it
later on the path, and sets the context of the origin (#467). -/
def Prog.FwdInv (p : Prog) (w : WalkFor) (bt it : Nat) (S : List (Nat × (Nat × Option Nat))) (s : St)
    (g : Ghost) : Prop :=
  ∀ cm, p.Cov w bt it S s.blk s.idx cm → p.den g cm.1 = some w.a →
    (g.heap w.a).ok Sources.all ∨ (w.inChain = true ∧ g.clean w.a = true) ∨
      ∃ v, cm.2 = some v ∧ g.org v = some w.a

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

theorem Prog.visit_on {w : WalkFor} {c : Nat} {m : Option Nat} {x : Nat} (h : p.visit w c m x = .on) :
    p.ctxCallOn w x c m = .none ∧ x ≠ w.a := by
  unfold Prog.visit at h
  cases hc : p.ctxCallOn w x c m <;> simp only [hc] at h
  · by_cases hx : x = w.a
    · simp only [hx, ↓reduceIte] at h; split at h <;> cases h
    · exact ⟨rfl, hx⟩
  · cases h
  · cases h

theorem Prog.visit_stop {w : WalkFor} {c : Nat} {m : Option Nat} {x : Nat} (h : p.visit w c m x = .stop) :
    p.ctxCallOn w x c m = .set ∨ (p.ctxCallOn w x c m = .none ∧ x = w.a ∧ w.inChain = true) := by
  unfold Prog.visit at h
  cases hc : p.ctxCallOn w x c m <;> simp only [hc] at h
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
theorem Prog.ctxCallOn_set {w : WalkFor} {x c : Nat} {m : Option Nat} (h : p.ctxCallOn w x c m = .set) :
    ∃ rv, p.ctxCallOf x = some (rv, false) ∧
      ((p.sources rv = [w.a] ∧ (p.mayNil rv = false ∨ p.nonNilAt rv (p.defBlk x) = true)) ∨
        ∃ φ ψ, p.phiOf c = some φ ∧ p.phiOf rv = some ψ ∧ p.rootOf φ = p.rootOf ψ) := by
  unfold Prog.ctxCallOn at h
  split at h
  · split at h
    · cases h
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
walk does not pass over, unless the path remembers its receiver. -/
theorem Prog.ctxCallOn_fresh {w : WalkFor} {x y c : Nat} {m : Option Nat} (hcc : p.ctxCallOf x = some (y, true))
    (ha : w.a ∈ p.sources y) (hm : m ≠ some y) : p.ctxCallOn w x c m = .fresh := by
  simp [Prog.ctxCallOn, hcc, ha, hm]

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

theorem Prog.FwdInv.init (w : WalkFor) (tb ti : Nat) (S : List (Nat × (Nat × Option Nat))) (iv orc : List Nat) :
    p.FwdInv w tb ti S (p.initSt iv orc) Ghost.init := by
  intro c _ _
  left
  simp [Ghost.init, Val.ok]

theorem Prog.FwdInv.exec (hwf : p.wfPlace = true) {w : WalkFor} {tb ti : Nat} {S : List (Nat × (Nat × Option Nat))}
    (hc : p.Cert w tb ti S) {s : St} {g : Ghost} (hI : p.GInv s g)
    (hF : p.FwdInv w tb ti S s g) {blk : Block} {x : Nat} (hb : p.blocks[s.blk]? = some blk)
    (hx : blk.instrs[s.idx]? = some x) {log' : Log Val} (hlog : log' ∈ p.exec x s.log) :
    p.FwdInv w tb ti S { s with idx := s.idx + 1, log := log' } (p.ghostCall x log' g) := by
  intro cm hcov hden
  obtain ⟨c, m⟩ := cm
  obtain ⟨k, blk', m0, hb', hst, hps⟩ := hcov
  simp only at hb' hst hps hden ⊢
  rw [hb] at hb'
  cases hb'
  have hxu := hI.undef hwf hb hx
  have hnp := p.instr_not_phi hwf hb (List.mem_of_getElem? hx)
  have horg : ∀ v, v ≠ x → (p.ghostCall x log' g).org v = g.org v := by
    intro v hv
    apply p.ghostCall_org hv
  have hden' : p.den g c = some w.a := by
    rw [← hden]
    symm
    apply p.den_of_org
    intro ψ edges hψ
    have : ψ ≠ x := by rintro rfl; exact hnp edges hψ
    exact p.ghostCall_org this log' g
  obtain ⟨o, ho, _⟩ := hc.out hst
  have hscan : p.scanDown w c blk.instrs k m0 = p.scanDown w c blk.instrs (s.idx + 1) m :=
    p.scan_passes k m0 m hps
  -- A value the ghost has an event for is defined, so it is not `x`.
  have hnex : ∀ v a', g.org v = some a' → v ≠ x := by
    rintro v a' hv rfl
    exact hxu (hI.orgDef _ a' hv)
  cases hv : p.visit w c m x with
  | abort =>
    exfalso
    have : p.scanDown w c blk.instrs k m0 = (.abort, m) := by rw [hscan]; simp [Prog.scanDown, hx, hv]
    simp [Prog.itemOut, hb, this] at ho
  | on =>
    have hcov : p.Cov w tb ti S s.blk s.idx (c, p.setPast m x) :=
      ⟨k, blk, m0, hb, hst, p.passTo_step hx k m0 m hps hv⟩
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
    · -- The path remembers a value that is the origin: a `Ctx` call given
      -- the context in scope runs on it later (#467).
      by_cases hund : ∃ v, m = some v ∧ g.org v = some w.a
      · obtain ⟨v, hmv, hva⟩ := hund
        right; right
        exact ⟨v, hmv, by rw [horg v (hnex v _ hva)]; exact hva⟩
      · have hno : ∀ ei y fresh e, p.ops[x]? = some (.call ei (some y) fresh) → catalog[ei]? = some e →
            e.keepsEvent = true → e.effect = .setsSlot true → g.org y ≠ some w.a := by
          intro ei y fresh e hop he hk hs hya
          cases fresh with
          | false => exact hset ⟨ei, y, e, hop, he, hk, hs, hya⟩
          | true =>
            have hcc := p.ctxCallOf_of hop he
              (catalog_sets_ctxCall e (mem_catalog he) (Entry.keepsEvent_spec hk).1 hs)
            have hmy : m ≠ some y := fun hmy => hund ⟨y, hmy, hya⟩
            have := p.ctxCallOn_fresh (c := c) hcc (hI.orgSome y _ hya) hmy
            rw [hnone] at this
            cases this
        obtain ⟨hh, hcl⟩ := p.ghostCall_heap (Ne.symm hxa) log' g hno
        rw [hh, hcl]
        rcases hF (c, p.setPast m x) hcov hden' with h | h | ⟨v, hmv, hva⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exfalso
          simp only [Prog.setPast] at hmv
          split at hmv
          · -- A `Ctx` call given the context in scope on the origin.
            rename_i rv hcc
            cases hmv
            obtain ⟨ei, e, hop, he, hrecv, hs⟩ := p.ctxCallOf_spec hcc
            exact hset ⟨ei, v, e, hop, he, by simp [Entry.keepsEvent, hrecv, hs], hs, hva⟩
          · split at hmv
            · cases hmv
            · exact hund ⟨v, hmv, hva⟩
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
      · exact Or.inr (Or.inl ⟨hin, h⟩)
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

theorem Prog.FwdInv.enter (hwf : p.wfPlace = true) {w : WalkFor} {tb ti : Nat} {S : List (Nat × (Nat × Option Nat))}
    (hw : p.WalkHyp w tb ti) (hc : p.Cert w tb ti S) {s : St} {g : Ghost} (hR : Reach p s) (hI : p.GInv s g)
    (hF : p.FwdInv w tb ti S s g) {blk bt : Block} {b' : Nat} (hb : p.blocks[s.blk]? = some blk)
    (hx : blk.instrs[s.idx]? = none) (hb' : b' ∈ blk.succs) (hbt : p.blocks[b']? = some bt) :
    p.FwdInv w tb ti S { s with blk := b', idx := 0, prev := s.blk, log := s.log ++ p.phiEntries bt s.blk s.log }
      (p.ghostEnter bt s.blk s.log g) := by
  intro cm hcov hden
  obtain ⟨c, m⟩ := cm
  obtain ⟨k, blk', m0, hb'', hst, hps⟩ := hcov
  simp only at hb'' hst hps hden ⊢
  rw [hbt] at hb''
  cases hb''
  have hI' := hI.enter hwf hb hb' hbt
  have hlt : s.blk < b' := (p.wfPlace_block hwf hb).1 b' hb'
  have hscan : p.scanDown w (c, m0).1 bt.instrs k (c, m0).2 = (.on, m) := by
    rw [p.scan_passes k m0 m hps]; rfl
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
  have hcovS : ∀ cm', (s.blk, cm') ∈ S → p.Cov w tb ti S s.blk s.idx cm' := by
    rintro ⟨c', m'⟩ hm
    refine ⟨p.blockLen s.blk, blk, m', hb, Or.inr ⟨hm, rfl⟩, ?_⟩
    rw [p.blockLen_eq hb, ← hsidx]
    exact p.passTo_refl _ _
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
  · have hmem : (s.blk, (p.carriedInto bt (bt.preds.idxOf s.blk) c, bt.clearSet m)) ∈ S := by
      apply hoS
      refine List.mem_filterMap.2 ⟨bt.preds.idxOf s.blk, List.mem_range.2 hj, ?_⟩
      simp [hE, hjp]
    -- What the path remembers past the top of the block is not a Phi of it,
    -- which entering it does not change.
    have hkeep : ∀ v, bt.clearSet m = some v → m = some v ∧ v ∉ bt.phis := by
      intro v hv
      cases m with
      | none => cases hv
      | some v' =>
        simp only [Block.clearSet] at hv
        split at hv
        · cases hv
        · rename_i hnc
          cases hv
          exact ⟨rfl, fun h => hnc (List.contains_iff_mem.2 h)⟩
    refine (fun hd => ?_) (?_ : p.den g (p.carriedInto bt (bt.preds.idxOf s.blk) c) = some w.a)
    · rcases hF _ (hcovS _ hmem) hd with h | h | ⟨v, hmv, hva⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · obtain ⟨hmv', hvp⟩ := hkeep v hmv
        exact Or.inr (Or.inr ⟨v, hmv', by rw [p.ghostEnter_org_ne hvp]; exact hva⟩)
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

theorem GReach.fwd {p : Prog} (hwf : p.wfPlace = true) {w : WalkFor} {tb ti : Nat} {S : List (Nat × (Nat × Option Nat))}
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
        have hcov : p.Cov w s.blk s.idx S s.blk s.idx (r, none) :=
          ⟨s.idx, blk, none, hb, Or.inl ⟨rfl, rfl, rfl⟩, p.passTo_refl _ _⟩
        rcases hF (r, none) hcov (hI.agree r a hra) with hok | ⟨hin, hcl⟩ | ⟨_, hv, _⟩
        · exact hok
        · exact hend (by simpa [w] using hin) hcl
        · cases hv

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
