import ZerologLintCtx.InPlaceGhost

/-!
# Every run keeps what the ghost says

`GInv` is what a run of `Prog.wfPlace` keeps with its ghost (`GReach.ginv`):
the event a value is is one of its sources, or the value may be nil, and
while no `Ctx` call given a fresh context has run on an event, a snapshot
that has context means that the event has it (`GInv.mono`). `InPlaceSound.lean`
proves `inPlace_sound` from it.
-/

namespace ZerologLintCtx

open Verdict

/-! ## Steps of a run of a program of `Prog.wfPlace` -/

section run

variable {p : Prog}

theorem Prog.exec_nil {x : Nat} {log log' : Log Val} (hop : p.ops[x]? = some .nilConst)
    (h : log' ∈ p.exec x log) : log' = log ++ [(x, .nil)] := by
  simpa [Prog.exec, hop] using h

theorem Prog.exec_call {x ei : Nat} {recv : Option Nat} {fresh : Bool} {log log' : Log Val}
    (hop : p.ops[x]? = some (.call ei recv fresh)) (h : log' ∈ p.exec x log) :
    ∃ e r, catalog[ei]? = some e ∧ recvVal log recv = some r ∧
      (∀ w, e.results fresh r = some w → log' = log ++ [(x, w)]) ∧
      (log' = log ∨ ∃ w, log' = log ++ [(x, w)]) := by
  simp only [Prog.exec, hop] at h
  cases he : catalog[ei]? with
  | none => simp [he] at h
  | some e =>
    simp only [he] at h
    cases hr : recvVal log recv with
    | none => simp [hr] at h
    | some r =>
      simp only [hr] at h
      refine ⟨e, r, rfl, rfl, ?_, ?_⟩
      · intro w hw
        simpa [hw] using h
      · cases hw : e.results fresh r with
        | some w => simp only [hw, List.mem_singleton] at h; exact Or.inr ⟨w, h⟩
        | none =>
          simp only [hw] at h
          split at h
          · exact Or.inl (List.mem_singleton.1 h)
          · obtain ⟨v, _, hv⟩ := List.mem_map.1 h
            exact Or.inr ⟨v, hv.symm⟩

theorem Prog.recvVal_some {log : Log Val} {y : Nat} {r : Val} (h : recvVal log (some y) = some r) :
    lookup log y = some r := h

/-- No closure is made, so none escapes. -/
theorem Prog.escRuns_place (hwf : p.wfPlace = true) (s : St) : p.escRuns s = [] := by
  unfold Prog.escRuns
  split
  · refine List.filterMap_eq_nil_iff.2 fun c _ => ?_
    cases hop : p.ops[c.1]? with
    | none => rfl
    | some op => rcases p.wfPlace_op hwf hop with h | ⟨_, _, _, h⟩ | ⟨_, h⟩ <;> subst h <;> rfl
  · rfl

/-- A step from an instruction runs it. -/
theorem Prog.step_instr (hwf : p.wfPlace = true) {s t : St} {blk : Block} {x : Nat}
    (hb : p.blocks[s.blk]? = some blk) (hx : blk.instrs[s.idx]? = some x) (ht : t ∈ p.step s) :
    ∃ log', log' ∈ p.exec x s.log ∧ t = { s with idx := s.idx + 1, log := log' } := by
  rw [Prog.step, Prog.escRuns_place hwf, List.append_nil] at ht
  simp only [Prog.stepIn, hb, hx] at ht
  cases hop : p.ops[x]? with
  | none =>
    simp only [hop, Option.any_none] at ht
    simp [Prog.exec, hop] at ht
  | some op =>
    rcases p.wfPlace_op hwf hop with h | ⟨ei, recv, fresh, h⟩ | ⟨edges, h⟩ <;> subst h <;>
      simp only [hop, Option.any_some, Op.isMem, Bool.false_eq_true, ↓reduceIte, List.mem_map] at ht <;>
      obtain ⟨log', h1, h2⟩ := ht <;> exact ⟨log', h1, h2.symm⟩

/-- A step from the end of a block enters a block after it that the run may
enter, with its Phis. -/
theorem Prog.step_end (hwf : p.wfPlace = true) {s t : St} {blk : Block} (hb : p.blocks[s.blk]? = some blk)
    (hx : blk.instrs[s.idx]? = none) (hret : s.ret = none) (ht : t ∈ p.step s) :
    ∃ b' bt, b' ∈ blk.succs ∧ p.blocks[b']? = some bt ∧ bt.admits s.log = true ∧
      t = { s with blk := b', idx := 0, prev := s.blk, log := s.log ++ p.phiEntries bt s.blk s.log } := by
  rw [Prog.step, Prog.escRuns_place hwf, List.append_nil] at ht
  simp only [Prog.stepIn, hb, hx] at ht
  simp only [hret] at ht
  split at ht
  · split at ht
    · split at ht
      · rename_i e hop
        rcases p.wfPlace_op hwf hop with h | ⟨_, _, _, h⟩ | ⟨_, h⟩ <;> cases h
      · simp at ht
    · simp at ht
  · obtain ⟨b', hb', ht'⟩ := List.mem_filterMap.1 ht
    cases hbt : p.blocks[b']? with
    | none => simp [hbt] at ht'
    | some bt =>
      simp only [hbt] at ht'
      split at ht'
      · rename_i hadm
        simp only [Option.some.injEq] at ht'
        exact ⟨b', bt, hb', hbt, hadm, by rw [← ht', hret]⟩
      · cases ht'

theorem Prog.gstep_instr {s t : St} {g : Ghost} {blk : Block} {x : Nat}
    (hb : p.blocks[s.blk]? = some blk) (hx : blk.instrs[s.idx]? = some x) :
    p.gstep s t g = p.ghostCall x t.log g := by
  simp [Prog.gstep, hb, hx]

theorem Prog.gstep_end {s t : St} {g : Ghost} {blk bt : Block}
    (hb : p.blocks[s.blk]? = some blk) (hx : blk.instrs[s.idx]? = none) (hbt : p.blocks[t.blk]? = some bt) :
    p.gstep s t g = p.ghostEnter bt s.blk s.log g := by
  simp [Prog.gstep, hb, hx, hbt]

/-- A Phi of a block reads its edge from before the block, and the Phis are
each once in the block. -/
theorem lookup_filterMap_pair {xs : List Nat} (hnd : xs.Nodup) (f : Nat → Option Val) (v : Nat) :
    lookup (xs.filterMap fun x => (f x).map (x, ·)) v = if v ∈ xs then f v else none := by
  induction xs with
  | nil => simp [lookup]
  | cons y ys ih =>
    have hy : y ∉ ys := (List.nodup_cons.1 hnd).1
    have ih := ih (List.nodup_cons.1 hnd).2
    rw [List.filterMap_cons]
    cases hf : f y with
    | none =>
      simp only [Option.map_none]
      rw [ih]
      by_cases hv : v = y
      · subst hv; simp [hy, hf]
      · simp [hv]
    | some w =>
      simp only [Option.map_some]
      rw [show ((y, w) :: List.filterMap (fun x => (f x).map (x, ·)) ys) =
        [(y, w)] ++ List.filterMap (fun x => (f x).map (x, ·)) ys from rfl, lookup_append, ih]
      by_cases hv : v = y
      · subst hv; simp [hy, hf, lookup]
      · have : (y == v) = false := by simp; omega
        have hl : lookup [(y, w)] v = none := by simp [lookup, this]
        rw [hl]
        by_cases hvs : v ∈ ys
        · simp [hv, hvs]
        · simp [hv, hvs]

theorem Prog.lookup_phiEntries {bt : Block} (hnd : bt.phis.Nodup) (prev : Nat) (log : Log Val) (v : Nat) :
    lookup (log ++ p.phiEntries bt prev log) v =
      if v ∈ bt.phis then (p.phiVal bt prev log v).or (lookup log v) else lookup log v := by
  rw [lookup_append]
  unfold Prog.phiEntries
  rw [lookup_filterMap_pair hnd]
  by_cases hv : v ∈ bt.phis <;> simp [hv]

end run

/-! ## What the ghost agrees with -/

/-- The event that `v` is, as far as the program tells it: the origin of `v`,
or the event that the Phi of events it is is. A Phi that is not defined yet is
none. -/
def Prog.den (p : Prog) (g : Ghost) (v : Nat) : Option Nat :=
  match p.phiOf v with
  | some ψ => g.org ψ
  | none => some (p.originOf p.ops.length v)

/-- `v` is a Phi or an instruction before the point of `s`. -/
def Prog.Before (p : Prog) (s : St) (v : Nat) : Prop :=
  p.defBlk v < s.blk ∨ (p.defBlk v = s.blk ∧ ∃ blk, p.blocks[s.blk]? = some blk ∧
     (v ∈ blk.phis ∨ ∃ j, j < s.idx ∧ blk.instrs[j]? = some v))

/-- A run at the point before the `i`th instruction of block `b` has got to the
instruction at `m` on its way: `m` is in `b`, not after the point, or `b` is a
block that a path from the block of `m` enters. -/
def Prog.Upto (p : Prog) (m : Nat × Nat) (b i : Nat) : Prop :=
  (b = m.1 ∧ m.2 ≤ i) ∨ ∃ c ∈ p.succsOf m.1, Steps p.succsOf c b

/-- A `Ctx` call given a fresh context that can run on `a` is one that a run
at the point before the `i`th instruction of block `b` has got to. -/
def Prog.FreshRan (p : Prog) (a b i : Nat) : Prop :=
  ∃ x y fb j blk, p.ctxCallOf x = some (y, true) ∧ a ∈ p.sources y ∧ p.blocks[fb]? = some blk ∧
    blk.instrs[j]? = some x ∧ p.Upto (fb, j) b i

/-- A run that enters a block after `b` has passed the block of `m`. -/
theorem Prog.Upto.enter {p : Prog} {m : Nat × Nat} {b i b' : Nat} (h : p.Upto m b i) (hb' : b' ∈ p.succsOf b) :
    ∃ c ∈ p.succsOf m.1, Steps p.succsOf c b' := by
  rcases h with ⟨rfl, _⟩ | ⟨c, hc, hs⟩
  · exact ⟨b', hb', Steps.refl _⟩
  · exact ⟨c, hc, Steps.tail hs hb'⟩

theorem Prog.FreshRan.next {p : Prog} {a b i : Nat} (h : p.FreshRan a b i) : p.FreshRan a b (i + 1) := by
  obtain ⟨x, y, fb, j, blk, h1, h2, h3, h4, h5⟩ := h
  refine ⟨x, y, fb, j, blk, h1, h2, h3, h4, ?_⟩
  rcases h5 with ⟨h5, h6⟩ | h5
  · exact Or.inl ⟨h5, by simp only at h6 ⊢; omega⟩
  · exact Or.inr h5

theorem Prog.FreshRan.enter {p : Prog} {a b i b' : Nat} (h : p.FreshRan a b i) (hb' : b' ∈ p.succsOf b) :
    p.FreshRan a b' 0 := by
  obtain ⟨x, y, fb, j, blk, h1, h2, h3, h4, h5⟩ := h
  exact ⟨x, y, fb, j, blk, h1, h2, h3, h4, Or.inr (h5.enter hb')⟩

/-- What every run keeps, with its ghost. -/
structure Prog.GInv (p : Prog) (s : St) (g : Ghost) : Prop where
  blk : ∃ blk, p.blocks[s.blk]? = some blk ∧ s.idx ≤ blk.instrs.length
  ret : s.ret = none
  before : ∀ v, Defined s.log v → p.Before s v
  orgDef : ∀ v a, g.org v = some a → Defined s.log v
  orgOrigin : ∀ v a, g.org v = some a → Defined s.log a
  heapNil : ∀ a, ¬ Defined s.log a → g.heap a = .nil
  orgSome : ∀ v o, g.org v = some o → o ∈ p.sources v
  orgNone : ∀ v, Defined s.log v → g.org v = none → p.mayNil v = true
  agree : ∀ v o, g.org v = some o → p.den g v = some o
  phiNone : ∀ v ψ, Defined s.log v → g.org v = none → p.phiOf v = some ψ → g.org ψ = none
  mono : ∀ v a u, g.clean a = true → g.org v = some a → lookup s.log v = some u → u.ok Sources.all →
    (g.heap a).ok Sources.all
  clean : ∀ a, g.clean a = false → p.FreshRan a s.blk s.idx
  /-- A value that is no event is the nil event. -/
  orgNil : ∀ v, Defined s.log v → g.org v = none → lookup s.log v = some .nil
  /-- A value that a nil check rules nil out for in the block is not nil
  (`Prog.nonNilAt`). -/
  guard : ∀ v, p.nonNilAt v s.blk = true → ∃ u, lookup s.log v = some u ∧ u ≠ .nil
  /-- The Phi of a value that is defined is the event of each Phi on the way
  to its root (`Prog.rootOfF`, #448). -/
  phiRoot : ∀ v ψ f, Defined s.log v → p.phiOf v = some ψ → g.org ψ = g.org (p.rootOfF f ψ)

/-! ## Facts the invariant is proved from -/

section facts

variable {p : Prog}

theorem mem_catalog {ei : Nat} {e : Entry} (he : catalog[ei]? = some e) : e ∈ catalog :=
  List.mem_of_getElem? he

theorem Prog.instr_not_phi (hwf : p.wfPlace = true) {b : Nat} {blk : Block} (hb : p.blocks[b]? = some blk)
    {x : Nat} (hx : x ∈ blk.instrs) (edges : List Nat) : p.ops[x]? ≠ some (.phi edges) := by
  intro hop
  have hcore := p.wf_core (p.wfPlace_wf hwf)
  unfold Prog.wfCore at hcore
  simp only [Bool.and_eq_true] at hcore
  have := List.all_eq_true.1 hcore.1.2 blk (List.mem_of_getElem? hb)
  simp only [Bool.and_eq_true] at this
  have := List.all_eq_true.1 this.2 x hx
  simp [hop] at this

theorem Prog.chain_originOf (v : Nat) : ∀ f, p.Chain v (p.originOf f v)
  | 0 => Prog.Chain.refl v
  | f + 1 => by
    simp only [Prog.originOf]
    cases h : p.sameRecv v with
    | none => exact Prog.Chain.refl v
    | some r => exact Prog.Chain.head h (Prog.chain_originOf r f)

theorem Prog.Chain.steps {c w : Nat} (h : p.Chain c w) : Steps p.evNext c w := by
  induction h with
  | refl => exact Steps.refl _
  | head hcy _ ih => exact Steps.trans (Steps.single (p.sameRecv_evNext hcy)) ih

/-- The Phi of events that a value is is defined in its block or one before. -/
theorem Prog.defBlk_phiOf (hwf : p.wfPlace = true) {v ψ : Nat} (h : p.phiOf v = some ψ) :
    p.defBlk ψ ≤ p.defBlk v := by
  have ho := (p.phiOf_eq h).1
  rw [← ho]
  exact p.steps_defBlk hwf (p.chain_originOf v _).steps

theorem Prog.den_of_org {g g' : Ghost} (h : ∀ ψ edges, p.ops[ψ]? = some (.phi edges) → g'.org ψ = g.org ψ)
    (v : Nat) : p.den g' v = p.den g v := by
  unfold Prog.den
  cases hv : p.phiOf v with
  | none => rfl
  | some ψ =>
    obtain ⟨_, edges, hψ⟩ := p.phiOf_eq hv
    exact h ψ edges hψ

theorem Prog.den_same (hwf : p.wfPlace = true) (g : Ghost) {x y : Nat} (h : p.sameRecv x = some y) :
    p.den g x = p.den g y := by
  unfold Prog.den Prog.phiOf
  rw [p.originOf_same hwf h]

theorem Prog.den_origin {g : Ghost} {x : Nat} (hs : p.sameRecv x = none)
    (hnp : ∀ edges, p.ops[x]? ≠ some (.phi edges)) : p.den g x = some x := by
  unfold Prog.den
  have ho := p.originOf_self hs
  cases hv : p.phiOf x with
  | none => rw [ho]
  | some ψ =>
    obtain ⟨h1, edges, hψ⟩ := p.phiOf_eq hv
    rw [ho] at h1
    subst h1
    exact absurd hψ (hnp edges)

theorem Prog.sources_nil {v : Nat} (h : p.isNil v = true) : p.sources v = [] := by
  have hop : p.ops[v]? = some .nilConst := by simpa [Prog.isNil] using h
  have hs : p.sameRecv v = none := by simp [Prog.sameRecv, hop]
  have hn : p.evNext v = [] := by simp [Prog.evNext, hs, hop]
  have hr : ∀ w ∈ p.evReach v, w = v := by
    intro w hw
    obtain ⟨u, hu, hst⟩ := closeIter_steps _ hw
    rw [List.mem_singleton] at hu
    subst hu
    cases hst with
    | refl => rfl
    | tail h1 h2 =>
      rename_i y
      have : y = u := by
        clear h2
        induction h1 with
        | refl => rfl
        | tail _ h3 ih => subst ih; rw [hn] at h3; simp at h3
      subst this
      rw [hn] at h2; simp at h2
  apply List.eq_nil_iff_forall_not_mem.2
  intro w hw
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hw
  rw [hr w h1] at h2
  simp [Prog.isOrigin, hs, hop] at h2

/-- The ctx call that `x` is, from its op and entry. -/
theorem Prog.ctxCallOf_of {x ei y : Nat} {fresh : Bool} {e : Entry}
    (hop : p.ops[x]? = some (.call ei (some y) fresh)) (he : catalog[ei]? = some e)
    (hk : e.expected.kind = .source ∧ e.expected.recv = .event) : p.ctxCallOf x = some (y, fresh) := by
  simp [Prog.ctxCallOf, hop, he, hk]

theorem Prog.ctxCallOf_spec {x y : Nat} {fresh : Bool} (h : p.ctxCallOf x = some (y, fresh)) :
    ∃ ei e, p.ops[x]? = some (.call ei (some y) fresh) ∧ catalog[ei]? = some e ∧
      e.recv = .event ∧ e.effect = .setsSlot true := by
  unfold Prog.ctxCallOf at h
  split at h
  · rename_i ei r fr hop
    split at h
    · rename_i e he
      split at h
      · rename_i hk
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨ei, e, hop, he, catalog_ctxCall e (mem_catalog he) hk.1 hk.2⟩
      · simp at h
    · simp at h
  · simp at h

theorem Prog.sameRecv_of {x ei y : Nat} {fresh : Bool} {e : Entry}
    (hop : p.ops[x]? = some (.call ei (some y) fresh)) (he : catalog[ei]? = some e)
    (hk : e.keepsEvent = true) : p.sameRecv x = some y := by
  have hk' : e.recv = .event ∧ (e.effect = .returnsSelf ∨ e.effect = .setsSlot true) := by
    simpa [Entry.keepsEvent, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] using hk
  have := catalog_same_expected e (mem_catalog he) hk'.1 hk'.2
  simp [Prog.sameRecv, hop, he, this]

theorem Prog.lt_of_phi {x : Nat} {edges : List Nat} (h : p.ops[x]? = some (.phi edges)) : x < p.ops.length :=
  (List.getElem?_eq_some_iff.1 h).1

theorem defined_append {log : Log Val} {v : Nat} (m : Log Val) (h : Defined log v) :
    Defined (log ++ m) v := by
  unfold Defined at h ⊢
  rw [lookup_append]
  cases hm : lookup m v <;> simp_all

theorem lookup_snoc_ne {log : Log Val} {x v : Nat} {w : Val} (h : v ≠ x) :
    lookup (log ++ [(x, w)]) v = lookup log v := by
  rw [lookup_snoc]; simp [h]

/-- The instruction a run is at is not defined yet. -/
theorem Prog.GInv.undef (hwf : p.wfPlace = true) {s : St} {g : Ghost} (hI : p.GInv s g)
    {blk : Block} {x : Nat} (hb : p.blocks[s.blk]? = some blk) (hx : blk.instrs[s.idx]? = some x) :
    ¬ Defined s.log x := by
  intro hd
  have hxi : x ∈ blk.instrs := List.mem_of_getElem? hx
  obtain ⟨_, _, hnd, hdb, _, _⟩ := p.wfPlace_block hwf hb
  have hdx : p.defBlk x = s.blk := hdb x (List.mem_append_right _ hxi)
  rcases hI.before x hd with h | ⟨_, blk', hb', h⟩
  · omega
  · rw [hb] at hb'
    cases hb'
    rcases h with h | ⟨j, hj, hjx⟩
    · exact (List.nodup_append.1 hnd).2.2 x h x hxi rfl
    · have hnd' := (List.nodup_append.1 hnd).2.1
      have hlt : s.idx < blk.instrs.length := (List.getElem?_eq_some_iff.1 hx).1
      have := (hnd'.getElem?_inj hlt).1 (hx.trans hjx.symm)
      omega

/-- A value that is not a Phi, and not a method that returns its receiver, is
no Phi of events. -/
theorem Prog.phiOf_none_of {x : Nat} (hs : p.sameRecv x = none)
    (hnp : ∀ edges, p.ops[x]? ≠ some (.phi edges)) : p.phiOf x = none := by
  cases h : p.phiOf x with
  | none => rfl
  | some ψ =>
    obtain ⟨ho, edges, hψ⟩ := p.phiOf_eq h
    rw [p.originOf_self hs] at ho
    subst ho
    exact absurd hψ (hnp edges)

/-- Each edge of a Phi with a root is a value of that root. -/
theorem Prog.rootPhi_spec {ψ r : Nat} (h : p.rootPhi ψ = some r) :
    ∃ edges, p.ops[ψ]? = some (.phi edges) ∧ edges ≠ [] ∧ ∀ c ∈ edges, p.phiOf c = some r := by
  unfold Prog.rootPhi at h
  split at h
  · rename_i e es hop
    cases he : p.phiOf e with
    | none => simp [he] at h
    | some r' =>
      simp only [he] at h
      split at h
      · rename_i hall
        cases h
        refine ⟨e :: es, hop, by simp, fun c hc => ?_⟩
        rcases List.mem_cons.1 hc with rfl | hc
        · exact he
        · simpa using List.all_eq_true.1 hall c hc
      · cases h
  · cases h

/-- The root of a Phi is in a block before it. -/
theorem Prog.defBlk_rootPhi (hwf : p.wfPlace = true) {ψ r : Nat} (h : p.rootPhi ψ = some r) :
    p.defBlk r < p.defBlk ψ := by
  obtain ⟨edges, hop, hne, hall⟩ := p.rootPhi_spec h
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil edges hne
  exact Nat.lt_of_le_of_lt (p.defBlk_phiOf hwf (hall c hc)) (p.defBlk_edge_lt hwf hop hc)

/-- A root is a Phi. -/
theorem Prog.rootPhi_phi {ψ r : Nat} (h : p.rootPhi ψ = some r) : ∃ edges, p.ops[r]? = some (.phi edges) := by
  obtain ⟨edges, _, hne, hall⟩ := p.rootPhi_spec h
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil edges hne
  obtain ⟨_, es, hop⟩ := p.phiOf_eq (hall c hc)
  exact ⟨es, hop⟩

/-- Each step back to the root of a Phi is a Phi. -/
theorem Prog.rootOfF_phi {ψ : Nat} {es : List Nat} (h : p.ops[ψ]? = some (.phi es)) :
    ∀ f, ∃ es', p.ops[p.rootOfF f ψ]? = some (.phi es') := by
  intro f
  induction f generalizing ψ es with
  | zero => exact ⟨es, h⟩
  | succ k ih =>
    simp only [Prog.rootOfF]
    cases hr : p.rootPhi ψ with
    | none => exact ⟨es, h⟩
    | some r =>
      obtain ⟨es', hr'⟩ := p.rootPhi_phi hr
      exact ih hr'

/-- The root of a Phi is in its block or one before. -/
theorem Prog.defBlk_rootOfF (hwf : p.wfPlace = true) : ∀ f ψ, p.defBlk (p.rootOfF f ψ) ≤ p.defBlk ψ
  | 0, _ => Nat.le_refl _
  | f + 1, ψ => by
    simp only [Prog.rootOfF]
    cases hr : p.rootPhi ψ with
    | none => exact Nat.le_refl _
    | some r => exact Nat.le_trans (Prog.defBlk_rootOfF hwf f r) (Nat.le_of_lt (p.defBlk_rootPhi hwf hr))

/-- A value that is defined is the event of its Phi. -/
theorem Prog.GInv.org_phiOf {s : St} {g : Ghost} (hI : p.GInv s g) {v ψ : Nat} (hv : Defined s.log v)
    (hψ : p.phiOf v = some ψ) : g.org v = g.org ψ := by
  cases ho : g.org v with
  | none => exact (hI.phiNone v ψ hv ho hψ).symm
  | some o =>
    have := hI.agree v o ho
    simp only [Prog.den, hψ] at this
    exact this.symm

/-- The Phi of a value that is defined is the event of its root. -/
theorem Prog.GInv.org_rootOf {s : St} {g : Ghost} (hI : p.GInv s g) {v ψ : Nat} (hv : Defined s.log v)
    (hψ : p.phiOf v = some ψ) : g.org ψ = g.org (p.rootOf ψ) := by
  exact hI.phiRoot v ψ _ hv hψ

end facts

/-! ## Every run keeps `GInv` -/

section ginv

variable {p : Prog}

theorem Prog.GInv.init (hwf : p.wfPlace = true) (iv orc : List Nat) : p.GInv (p.initSt iv orc) Ghost.init where
  blk := by
    have hcore := p.wf_core (p.wfPlace_wf hwf)
    unfold Prog.wfCore at hcore
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcore
    have h0 : 0 < p.blocks.length := hcore.1.1.1
    exact ⟨p.blocks[0], by simp [Prog.initSt, List.getElem?_eq_getElem h0], by simp [Prog.initSt]⟩
  ret := rfl
  before := by intro v hv; simp [Defined, Prog.initSt, lookup] at hv
  orgDef := by intro v a h; simp [Ghost.init] at h
  orgOrigin := by intro v a h; simp [Ghost.init] at h
  heapNil := by intro a _; rfl
  orgSome := by intro v o h; simp [Ghost.init] at h
  orgNone := by intro v hv; simp [Defined, Prog.initSt, lookup] at hv
  agree := by intro v o h; simp [Ghost.init] at h
  phiNone := by intro v ψ hv; simp [Defined, Prog.initSt, lookup] at hv
  mono := by intro v a u _ h; simp [Ghost.init] at h
  clean := by intro a h; simp [Ghost.init] at h
  orgNil := by intro v hv; simp [Defined, Prog.initSt, lookup] at hv
  guard := by intro v h; simp [Prog.initSt, Prog.nonNilAt_entry] at h
  phiRoot := by intro v ψ f hv; simp [Defined, Prog.initSt, lookup] at hv

/-- A value appended to the log that was not defined leaves what a nil check
rules out. -/
theorem Prog.GInv.guard_snoc {s : St} {g : Ghost} (hI : p.GInv s g) {x : Nat} (hxu : ¬ Defined s.log x)
    (w : Val) : ∀ v, p.nonNilAt v s.blk = true → ∃ u, lookup (s.log ++ [(x, w)]) v = some u ∧ u ≠ .nil := by
  intro v h
  obtain ⟨u, hu, hne⟩ := hI.guard v h
  have hvx : v ≠ x := by rintro rfl; exact hxu (by simp [Defined, hu])
  exact ⟨u, by rw [lookup_snoc_ne hvx]; exact hu, hne⟩

/-- The point after an instruction: what was before the instruction, and it. -/
theorem Prog.before_exec {s : St} {blk : Block} {x : Nat} (hwf : p.wfPlace = true)
    (hb : p.blocks[s.blk]? = some blk) (hx : blk.instrs[s.idx]? = some x) (log' : Log Val) {v : Nat}
    (h : p.Before s v ∨ v = x) : p.Before { s with idx := s.idx + 1, log := log' } v := by
  rcases h with h | rfl
  · rcases h with h | ⟨h1, blk', hb', h2⟩
    · exact Or.inl h
    · refine Or.inr ⟨h1, blk', hb', ?_⟩
      rcases h2 with h2 | ⟨j, hj, hjv⟩
      · exact Or.inl h2
      · exact Or.inr ⟨j, by simp only; omega, hjv⟩
  · have hxi : v ∈ blk.instrs := List.mem_of_getElem? hx
    have := (p.wfPlace_block hwf hb).2.2.2.1 v (List.mem_append_right _ hxi)
    exact Or.inr ⟨this, blk, hb, Or.inr ⟨s.idx, by simp, hx⟩⟩

/-- An instruction that sets what event it is, and nothing else. -/
theorem Prog.GInv.exec_org (hwf : p.wfPlace = true) {s : St} {g : Ghost} (hI : p.GInv s g)
    {blk : Block} {x : Nat} (hb : p.blocks[s.blk]? = some blk) (hx : blk.instrs[s.idx]? = some x)
    {w : Val} {o : Option Nat}
    (hsome : ∀ a, o = some a → Defined s.log a ∧ a ∈ p.sources x ∧ p.den g x = some a ∧
      (g.clean a = true → w.ok Sources.all → (g.heap a).ok Sources.all))
    (hnone : o = none → p.mayNil x = true)
    (hphiNone : o = none → ∀ ψ, p.phiOf x = some ψ → g.org ψ = none) (hnil : o = none → w = .nil)
    (hphiRoot : ∀ ψ f, p.phiOf x = some ψ → g.org ψ = g.org (p.rootOfF f ψ)) :
    p.GInv { s with idx := s.idx + 1, log := s.log ++ [(x, w)] } { g with org := upd g.org x o } := by
  have hxu := hI.undef hwf hb hx
  have hnp := p.instr_not_phi hwf hb (List.mem_of_getElem? hx)
  have hlt : s.idx < blk.instrs.length := (List.getElem?_eq_some_iff.1 hx).1
  have hden : ∀ v, p.den { g with org := upd g.org x o } v = p.den g v := by
    apply p.den_of_org
    intro ψ edges hψ
    have : ψ ≠ x := by rintro rfl; exact hnp edges hψ
    simp [upd, this]
  have hdef : ∀ v, Defined (s.log ++ [(x, w)]) v ↔ v = x ∨ Defined s.log v := by
    intro v
    unfold Defined
    rw [lookup_snoc]
    by_cases hv : v = x <;> simp [hv]
  refine
    { blk := ⟨blk, hb, by simp only; omega⟩
      ret := hI.ret
      before := ?_
      orgDef := ?_
      orgOrigin := ?_
      heapNil := ?_
      orgSome := ?_
      orgNone := ?_
      agree := ?_
      phiNone := ?_
      mono := ?_
      clean := fun a h => (hI.clean a h).next
      orgNil := ?_
      guard := hI.guard_snoc hxu w
      phiRoot := ?_ }
  rotate_right 2
  · intro v hv h
    by_cases hvx : v = x
    · simp only [upd, hvx, ↓reduceIte] at h
      rw [hvx, lookup_snoc, if_pos rfl, hnil h]
    · simp only [upd, hvx, ↓reduceIte] at h
      rw [lookup_snoc_ne hvx]
      rcases (hdef v).1 hv with h' | h'
      · exact absurd h' hvx
      · exact hI.orgNil v h' h
  · intro v ψ f hv hψ
    obtain ⟨_, edges, hopψ⟩ := p.phiOf_eq hψ
    have hψx : ψ ≠ x := by rintro rfl; exact hnp edges hopψ
    have hrx : p.rootOfF f ψ ≠ x := by
      obtain ⟨es', hop⟩ := p.rootOfF_phi hopψ f
      intro h; rw [h] at hop; exact hnp es' hop
    simp only [upd, hψx, hrx, ↓reduceIte]
    by_cases hvx : v = x
    · rw [hvx] at hψ; exact hphiRoot ψ f hψ
    · rcases (hdef v).1 hv with h' | h'
      · exact absurd h' hvx
      · exact hI.phiRoot v ψ f h' hψ
  · intro v hv
    rcases (hdef v).1 hv with h | h
    · exact p.before_exec hwf hb hx _ (Or.inr h)
    · exact p.before_exec hwf hb hx _ (Or.inl (hI.before v h))
  · intro v a h
    apply (hdef v).2
    by_cases hv : v = x
    · exact Or.inl hv
    · simp only [upd, hv, ↓reduceIte] at h; exact Or.inr (hI.orgDef v a h)
  · intro v a h
    apply (hdef a).2
    by_cases hv : v = x
    · simp only [upd, hv, ↓reduceIte] at h; exact Or.inr (hsome a h).1
    · simp only [upd, hv, ↓reduceIte] at h; exact Or.inr (hI.orgOrigin v a h)
  · intro a ha
    exact hI.heapNil a (fun h => ha ((hdef a).2 (Or.inr h)))
  · intro v o' h
    by_cases hv : v = x
    · simp only [upd, hv, ↓reduceIte] at h; subst hv; exact (hsome o' h).2.1
    · simp only [upd, hv, ↓reduceIte] at h; exact hI.orgSome v o' h
  · intro v hv h
    by_cases hvx : v = x
    · simp only [upd, hvx, ↓reduceIte] at h; subst hvx; exact hnone h
    · simp only [upd, hvx, ↓reduceIte] at h
      rcases (hdef v).1 hv with h' | h'
      · exact absurd h' hvx
      · exact hI.orgNone v h' h
  · intro v o' h
    rw [hden]
    by_cases hv : v = x
    · simp only [upd, hv, ↓reduceIte] at h; subst hv; exact (hsome o' h).2.2.1
    · simp only [upd, hv, ↓reduceIte] at h; exact hI.agree v o' h
  · intro v ψ hv h hψ
    have hψx : ψ ≠ x := by
      obtain ⟨_, edges, hop⟩ := p.phiOf_eq hψ
      rintro rfl; exact hnp edges hop
    simp only [upd, hψx, ↓reduceIte]
    by_cases hvx : v = x
    · simp only [upd, hvx, ↓reduceIte] at h; rw [hvx] at hψ; exact hphiNone h ψ hψ
    · simp only [upd, hvx, ↓reduceIte] at h
      rcases (hdef v).1 hv with h' | h'
      · exact absurd h' hvx
      · exact hI.phiNone v ψ h' h hψ
  · intro v a u hc h hu hok
    by_cases hv : v = x
    · simp only [upd, hv, ↓reduceIte] at h
      subst hv
      rw [lookup_snoc] at hu
      simp only [↓reduceIte, Option.some.injEq] at hu
      subst hu
      exact (hsome a h).2.2.2 hc hok
    · simp only [upd, hv, ↓reduceIte] at h
      rw [lookup_snoc_ne hv] at hu
      exact hI.mono v a u hc h hu hok

/-- `Event.Ctx` on the event `a`: its state changes in place. -/
theorem Prog.GInv.ctx_heap {s : St} {g : Ghost} (hI : p.GInv s g) {x y a ei : Nat} {fresh : Bool} {e : Entry}
    {blk : Block} (hb : p.blocks[s.blk]? = some blk) (hx : blk.instrs[s.idx]? = some x)
    (hop : p.ops[x]? = some (.call ei (some y) fresh)) (he : catalog[ei]? = some e)
    (hctx : e.recv = .event ∧ e.effect = .setsSlot true) (hya : g.org y = some a) :
    p.GInv s { g with heap := upd g.heap a ((e.results fresh (g.heap a)).getD (g.heap a)),
                      clean := if fresh then upd g.clean a false else g.clean } := by
  have hda := hI.orgOrigin y a hya
  refine
    { blk := hI.blk
      ret := hI.ret
      before := hI.before
      orgDef := hI.orgDef
      orgOrigin := hI.orgOrigin
      heapNil := ?_
      orgSome := hI.orgSome
      orgNone := hI.orgNone
      agree := hI.agree
      phiNone := hI.phiNone
      mono := ?_
      clean := ?_
      orgNil := hI.orgNil
      guard := hI.guard
      phiRoot := hI.phiRoot }
  · intro a' ha'
    have : a' ≠ a := by rintro rfl; exact ha' hda
    simp only [upd, this, ↓reduceIte]
    exact hI.heapNil a' ha'
  · intro v a' u hc h hu hok
    by_cases ha : a' = a
    · subst ha
      cases fresh with
      | true => simp [upd] at hc
      | false =>
        simp only [upd, ↓reduceIte]
        exact catalog_ctx_ok e (mem_catalog he) hctx.1 hctx.2 _ (Val.mem_all _)
    · have hc' : g.clean a' = true := by
        cases fresh <;> simp_all [upd]
      simp only [upd, ha, ↓reduceIte]
      exact hI.mono v a' u hc' h hu hok
  · intro a' hc
    by_cases h : fresh = true ∧ a' = a
    · obtain ⟨rfl, rfl⟩ := h
      exact ⟨x, y, s.blk, s.idx, blk,
        p.ctxCallOf_of hop he (catalog_sets_ctxCall e (mem_catalog he) hctx.1 hctx.2),
        hI.orgSome y a' hya, hb, hx, Or.inl ⟨rfl, Nat.le_refl _⟩⟩
    · have hc' : g.clean a' = false := by
        cases fresh <;> by_cases ha : a' = a <;> simp_all [upd]
      exact hI.clean a' hc'

/-- A call that makes an event of its own. -/
theorem Prog.GInv.exec_new (hwf : p.wfPlace = true) {s : St} {g : Ghost} (hI : p.GInv s g)
    {blk : Block} {x : Nat} (hb : p.blocks[s.blk]? = some blk) (hx : blk.instrs[s.idx]? = some x)
    {w : Val} (horig : p.isOrigin x = true) :
    p.GInv { s with idx := s.idx + 1, log := s.log ++ [(x, w)] }
      ⟨upd g.org x (some x), upd g.heap x w, upd g.clean x true⟩ := by
  have hxu := hI.undef hwf hb hx
  have hnp := p.instr_not_phi hwf hb (List.mem_of_getElem? hx)
  have hlt : s.idx < blk.instrs.length := (List.getElem?_eq_some_iff.1 hx).1
  have hsr : p.sameRecv x = none := by
    unfold Prog.isOrigin at horig; simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at horig
    exact horig.1
  have hden : ∀ v, p.den ⟨upd g.org x (some x), upd g.heap x w, upd g.clean x true⟩ v = p.den g v := by
    apply p.den_of_org
    intro ψ edges hψ
    have : ψ ≠ x := by rintro rfl; exact hnp edges hψ
    simp [upd, this]
  have hdef : ∀ v, Defined (s.log ++ [(x, w)]) v ↔ v = x ∨ Defined s.log v := by
    intro v
    unfold Defined
    rw [lookup_snoc]
    by_cases hv : v = x <;> simp [hv]
  refine
    { blk := ⟨blk, hb, by simp only; omega⟩
      ret := hI.ret
      before := ?_
      orgDef := ?_
      orgOrigin := ?_
      heapNil := ?_
      orgSome := ?_
      orgNone := ?_
      agree := ?_
      phiNone := ?_
      mono := ?_
      clean := ?_
      orgNil := ?_
      guard := hI.guard_snoc hxu w
      phiRoot := ?_ }
  rotate_right 2
  · intro v hv h
    by_cases hvx : v = x
    · simp [upd, hvx] at h
    · simp only [upd, hvx, ↓reduceIte] at h
      rw [lookup_snoc_ne hvx]
      rcases (hdef v).1 hv with h' | h'
      · exact absurd h' hvx
      · exact hI.orgNil v h' h
  · intro v ψ f hv hψ
    obtain ⟨_, edges, hopψ⟩ := p.phiOf_eq hψ
    have hψx : ψ ≠ x := by rintro rfl; exact hnp edges hopψ
    have hrx : p.rootOfF f ψ ≠ x := by
      obtain ⟨es', hop⟩ := p.rootOfF_phi hopψ f
      intro h; rw [h] at hop; exact hnp es' hop
    simp only [upd, hψx, hrx, ↓reduceIte]
    by_cases hvx : v = x
    · rw [hvx, p.phiOf_none_of hsr hnp] at hψ; cases hψ
    · rcases (hdef v).1 hv with h' | h'
      · exact absurd h' hvx
      · exact hI.phiRoot v ψ f h' hψ
  · intro v hv
    rcases (hdef v).1 hv with h | h
    · exact p.before_exec hwf hb hx _ (Or.inr h)
    · exact p.before_exec hwf hb hx _ (Or.inl (hI.before v h))
  · intro v a h
    apply (hdef v).2
    by_cases hv : v = x
    · exact Or.inl hv
    · simp only [upd, hv, ↓reduceIte] at h; exact Or.inr (hI.orgDef v a h)
  · intro v a h
    apply (hdef a).2
    by_cases hv : v = x
    · simp only [upd, hv, ↓reduceIte, Option.some.injEq] at h; exact Or.inl h.symm
    · simp only [upd, hv, ↓reduceIte] at h; exact Or.inr (hI.orgOrigin v a h)
  · intro a ha
    have : a ≠ x := fun h => ha ((hdef a).2 (Or.inl h))
    simp only [upd, this, ↓reduceIte]
    exact hI.heapNil a (fun h => ha ((hdef a).2 (Or.inr h)))
  · intro v o h
    by_cases hv : v = x
    · simp only [upd, hv, ↓reduceIte, Option.some.injEq] at h
      subst hv; subst h
      exact p.mem_sources_self horig
    · simp only [upd, hv, ↓reduceIte] at h; exact hI.orgSome v o h
  · intro v hv h
    by_cases hvx : v = x
    · simp [upd, hvx] at h
    · simp only [upd, hvx, ↓reduceIte] at h
      rcases (hdef v).1 hv with h' | h'
      · exact absurd h' hvx
      · exact hI.orgNone v h' h
  · intro v o h
    rw [hden]
    by_cases hv : v = x
    · simp only [upd, hv, ↓reduceIte, Option.some.injEq] at h
      subst hv; subst h
      exact p.den_origin hsr hnp
    · simp only [upd, hv, ↓reduceIte] at h; exact hI.agree v o h
  · intro v ψ hv h hψ
    have hψx : ψ ≠ x := by
      obtain ⟨_, edges, hop⟩ := p.phiOf_eq hψ
      rintro rfl; exact hnp edges hop
    simp only [upd, hψx, ↓reduceIte]
    by_cases hvx : v = x
    · simp [upd, hvx] at h
    · simp only [upd, hvx, ↓reduceIte] at h
      rcases (hdef v).1 hv with h' | h'
      · exact absurd h' hvx
      · exact hI.phiNone v ψ h' h hψ
  · intro v a u hc h hu hok
    by_cases hv : v = x
    · simp only [upd, hv, ↓reduceIte, Option.some.injEq] at h
      subst hv; subst h
      rw [lookup_snoc] at hu
      simp only [↓reduceIte, Option.some.injEq] at hu
      subst hu
      simpa [upd] using hok
    · simp only [upd, hv, ↓reduceIte] at h
      have hax : a ≠ x := by
        rintro rfl
        exact hxu (hI.orgOrigin v _ h)
      rw [lookup_snoc_ne hv] at hu
      simp only [upd, hax, ↓reduceIte] at hc ⊢
      exact hI.mono v a u hc h hu hok
  · intro a hc
    by_cases hax : a = x
    · simp [upd, hax] at hc
    · simp only [upd, hax, ↓reduceIte] at hc
      exact (hI.clean a hc).next

/-- A call that gives no value, and is no event. -/
theorem Prog.GInv.exec_same (hwf : p.wfPlace = true) {s : St} {g : Ghost} (hI : p.GInv s g)
    {blk : Block} {x : Nat} (hb : p.blocks[s.blk]? = some blk) (hx : blk.instrs[s.idx]? = some x) :
    p.GInv { s with idx := s.idx + 1 } g := by
  have hlt : s.idx < blk.instrs.length := (List.getElem?_eq_some_iff.1 hx).1
  exact
    { blk := ⟨blk, hb, by simp only; omega⟩
      ret := hI.ret
      before := fun v hv => p.before_exec hwf hb hx s.log (Or.inl (hI.before v hv))
      orgDef := hI.orgDef
      orgOrigin := hI.orgOrigin
      heapNil := hI.heapNil
      orgSome := hI.orgSome
      orgNone := hI.orgNone
      agree := hI.agree
      phiNone := hI.phiNone
      mono := hI.mono
      clean := fun a h => (hI.clean a h).next
      orgNil := hI.orgNil
      guard := hI.guard
      phiRoot := hI.phiRoot }

end ginv

section ginvStep

variable {p : Prog}

theorem Entry.keepsEvent_spec {e : Entry} (hk : e.keepsEvent = true) :
    e.recv = .event ∧ (e.effect = .returnsSelf ∨ e.effect = .setsSlot true) := by
  simpa [Entry.keepsEvent, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] using hk

theorem Prog.sameRecv_none_of {x ei : Nat} {recv : Option Nat} {fresh : Bool} {e : Entry}
    (hop : p.ops[x]? = some (.call ei recv fresh)) (he : catalog[ei]? = some e)
    (hk : recv = none ∨ e.keepsEvent = false) : p.sameRecv x = none := by
  cases hs : p.sameRecv x with
  | none => rfl
  | some y =>
    exfalso
    obtain ⟨ei', fresh', e', hop', he', h1, h2⟩ := p.sameRecv_call hs
    rw [hop] at hop'
    simp only [Option.some.injEq, Op.call.injEq] at hop'
    obtain ⟨rfl, rfl, rfl⟩ := hop'
    rw [he] at he'
    cases he'
    obtain ⟨hr, heff⟩ := catalog_expected_same e (mem_catalog he) h1 h2
    rcases hk with hk | hk
    · cases hk
    · rcases heff with h | h <;> simp [Entry.keepsEvent, hr, h] at hk

theorem Prog.isOrigin_call {x ei : Nat} {recv : Option Nat} {fresh : Bool}
    (hop : p.ops[x]? = some (.call ei recv fresh)) (hs : p.sameRecv x = none) : p.isOrigin x = true := by
  simp [Prog.isOrigin, hs, hop]

theorem Prog.lt_of_ops {x : Nat} {op : Op} (h : p.ops[x]? = some op) : x < p.ops.length :=
  (List.getElem?_eq_some_iff.1 h).1

/-- A method that returns its receiver is the Phi of events its receiver is. -/
theorem Prog.phiOf_same (hwf : p.wfPlace = true) {x y : Nat} (h : p.sameRecv x = some y) :
    p.phiOf x = p.phiOf y := by
  unfold Prog.phiOf
  rw [p.originOf_same hwf h]

/-- An instruction keeps `GInv`. -/
theorem Prog.GInv.exec_step (hwf : p.wfPlace = true) {s : St} {g : Ghost} (hI : p.GInv s g)
    {blk : Block} {x : Nat} (hb : p.blocks[s.blk]? = some blk) (hx : blk.instrs[s.idx]? = some x)
    {log' : Log Val} (hlog : log' ∈ p.exec x s.log) :
    p.GInv { s with idx := s.idx + 1, log := log' } (p.ghostCall x log' g) := by
  have hxu := hI.undef hwf hb hx
  cases hop : p.ops[x]? with
  | none => simp [Prog.exec, hop] at hlog
  | some op =>
    rcases p.wfPlace_op hwf hop with h | ⟨ei, recv, fresh, h⟩ | ⟨edges, h⟩ <;> subst h
    · -- a nil event
      rw [p.exec_nil hop hlog]
      simp only [Prog.ghostCall, hop]
      exact hI.exec_org hwf hb hx (o := none) (by simp) (fun _ => p.mayNil_self (Or.inl (by simp [Prog.isNil, hop])))
        (fun _ ψ hψ => by
          rw [p.phiOf_none_of (by simp [Prog.sameRecv, hop]) (by simp [hop])] at hψ
          cases hψ) (fun _ => rfl)
        (fun ψ _ hψ => by
          rw [p.phiOf_none_of (by simp [Prog.sameRecv, hop]) (by simp [hop])] at hψ
          cases hψ)
    · obtain ⟨e, r, he, hr, hw, hor⟩ := p.exec_call hop hlog
      have hnew : (recv = none ∨ e.keepsEvent = false) →
          p.GInv { s with idx := s.idx + 1, log := log' } (p.ghostCall x log' g) := by
        intro hk
        have hg : p.ghostCall x log' g =
            if e.effect = .returnsNil then { g with org := upd g.org x none }
            else if (lookup log' x).isSome then
              { org := upd g.org x (some x), heap := upd g.heap x ((lookup log' x).getD .nil),
                clean := upd g.clean x true }
            else g := by
          rcases hk with hk | hk
          · subst hk; simp only [Prog.ghostCall, hop, he]
          · cases recv <;> simp only [Prog.ghostCall, hop, he, hk]
        rw [hg]
        by_cases hn : e.effect = .returnsNil
        · simp only [hn, ↓reduceIte]
          have : e.results fresh r = some .nil := by simp [Entry.results, hn]
          rw [hw _ this]
          exact hI.exec_org hwf hb hx (o := none) (by simp)
            (fun _ => p.mayNil_self (Or.inr (by simp [Prog.givesNil, hop, he, hn])))
            (fun _ ψ hψ => by
              rw [p.phiOf_none_of (p.sameRecv_none_of hop he hk) (by simp [hop])] at hψ
              cases hψ) (fun _ => rfl)
            (fun ψ _ hψ => by
              rw [p.phiOf_none_of (p.sameRecv_none_of hop he hk) (by simp [hop])] at hψ
              cases hψ)
        · simp only [hn, ↓reduceIte]
          have hsr := p.sameRecv_none_of hop he hk
          by_cases hd : (lookup log' x).isSome
          · simp only [hd, ↓reduceIte]
            rcases hor with rfl | ⟨w, rfl⟩
            · exact absurd hd hxu
            · rw [lookup_snoc]
              simp only [↓reduceIte, Option.getD_some]
              exact hI.exec_new hwf hb hx (p.isOrigin_call hop hsr)
          · simp only [hd, Bool.false_eq_true, ↓reduceIte]
            rcases hor with rfl | ⟨w, rfl⟩
            · exact hI.exec_same hwf hb hx
            · rw [lookup_snoc] at hd; simp at hd
      cases recv with
      | none => exact hnew (Or.inl rfl)
      | some y =>
        cases hk : e.keepsEvent with
        | false => exact hnew (Or.inr hk)
        | true =>
          obtain ⟨hrecv, heff⟩ := Entry.keepsEvent_spec hk
          have hsr := p.sameRecv_of hop he hk
          have hxn := p.lt_of_ops hop
          have hry : lookup s.log y = some r := hr
          have hdy : Defined s.log y := by simp [Defined, hry]
          have hres : ∃ w, e.results fresh r = some w := by
            rcases heff with h | h <;> simp [Entry.results, h]
          obtain ⟨w, hw'⟩ := hres
          rw [hw w hw']
          cases hya : g.org y with
          | none =>
            have hg : p.ghostCall x (s.log ++ [(x, w)]) g = { g with org := upd g.org x none } := by
              simp [Prog.ghostCall, hop, he, hk, hya]
            rw [hg]
            exact hI.exec_org hwf hb hx (o := none) (by simp)
              (fun _ => p.mayNil_step hwf hxn (p.sameRecv_nilNext hsr) (hI.orgNone y hdy hya))
              (fun _ ψ hψ => hI.phiNone y ψ hdy hya (by rwa [← p.phiOf_same hwf hsr]))
              (fun _ => by
                -- The receiver is the nil event, and so is what it returns.
                have hrn : r = .nil := by
                  have := hI.orgNil y hdy hya
                  rw [hry] at this
                  exact Option.some.inj this
                subst hrn
                rcases heff with h | h <;> simp [Entry.results, h] at hw' <;> exact hw'.symm)
              (fun ψ f hψ => hI.phiRoot y ψ f hdy (by rwa [← p.phiOf_same hwf hsr]))
          | some a =>
            have hsa : a ∈ p.sources x := p.sources_step hwf hxn (p.sameRecv_evNext hsr) (hI.orgSome y a hya)
            have hda := hI.orgOrigin y a hya
            by_cases hs : e.effect = .setsSlot true
            · have hg : p.ghostCall x (s.log ++ [(x, w)]) g =
                  { g with heap := upd g.heap a ((e.results fresh (g.heap a)).getD (g.heap a)),
                           clean := if fresh then upd g.clean a false else g.clean,
                           org := upd g.org x (some a) } := by
                simp [Prog.ghostCall, hop, he, hk, hya, hs]
              rw [hg]
              have h1 := hI.ctx_heap hb hx hop he ⟨hrecv, hs⟩ hya
              refine h1.exec_org hwf hb hx (o := some a) ?_ (by simp) (by simp) (by simp)
                (fun ψ f hψ => hI.phiRoot y ψ f hdy (by rwa [← p.phiOf_same hwf hsr]))
              intro a' ha'
              cases ha'
              refine ⟨hda, hsa, ?_, ?_⟩
              · rw [p.den_same hwf _ hsr]; exact hI.agree y a hya
              · intro hc _
                cases fresh with
                | true => simp [upd] at hc
                | false =>
                  simp only [upd, ↓reduceIte]
                  exact catalog_ctx_ok e (mem_catalog he) hrecv hs _ (Val.mem_all _)
            · have hself : e.effect = .returnsSelf := by
                rcases heff with h | h
                · exact h
                · exact absurd h hs
              have hwr : w = r := by
                simp [Entry.results, hself] at hw'; exact hw'.symm
              subst hwr
              have hg : p.ghostCall x (s.log ++ [(x, w)]) g = { g with org := upd g.org x (some a) } := by
                simp [Prog.ghostCall, hop, he, hk, hya, hs]
              rw [hg]
              refine hI.exec_org hwf hb hx (o := some a) ?_ (by simp) (by simp) (by simp)
                (fun ψ f hψ => hI.phiRoot y ψ f hdy (by rwa [← p.phiOf_same hwf hsr]))
              intro a' ha'
              cases ha'
              refine ⟨hda, hsa, ?_, ?_⟩
              · rw [p.den_same hwf _ hsr]; exact hI.agree y a hya
              · intro hc hok
                exact hI.mono y a w hc hya hry hok
    · exact absurd hop (p.instr_not_phi hwf hb (List.mem_of_getElem? hx) edges)

end ginvStep

section ginvEnter

variable {p : Prog}

theorem Prog.before_le {s : St} {v : Nat} (h : p.Before s v) : p.defBlk v ≤ s.blk := by
  rcases h with h | ⟨h, _⟩ <;> omega

theorem Prog.phiEdge_spec {bt : Block} {prev v c : Nat} (h : p.phiEdge bt prev v = some c) :
    ∃ edges, p.ops[v]? = some (.phi edges) ∧ c ∈ edges := by
  unfold Prog.phiEdge at h
  split at h
  · rename_i edges hop
    exact ⟨edges, hop, List.mem_of_getElem? h⟩
  · simp at h

theorem Prog.phiVal_eq (bt : Block) (prev : Nat) (log : Log Val) (v : Nat) :
    p.phiVal bt prev log v = (p.phiEdge bt prev v).bind (lookup log) := by
  unfold Prog.phiVal Prog.phiEdge
  cases hop : p.ops[v]? with
  | none => rfl
  | some op =>
    cases op <;> try rfl
    rename_i edges
    simp only
    cases edges[bt.preds.idxOf prev]? <;> rfl

theorem Prog.sameRecv_phi {v : Nat} {edges : List Nat} (h : p.ops[v]? = some (.phi edges)) : p.sameRecv v = none := by
  simp [Prog.sameRecv, h]

theorem Prog.phiOf_phi {v : Nat} {edges : List Nat} (h : p.ops[v]? = some (.phi edges)) : p.phiOf v = some v :=
  p.phiOf_of_phi (p.originOf_self (p.sameRecv_phi h)) h

/-- Entering a block keeps `GInv`. -/
theorem Prog.GInv.enter (hwf : p.wfPlace = true) {s : St} {g : Ghost} (hI : p.GInv s g)
    {blk bt : Block} {b' : Nat} (hb : p.blocks[s.blk]? = some blk) (hb' : b' ∈ blk.succs)
    (hbt : p.blocks[b']? = some bt) (hadm : bt.admits s.log = true) :
    p.GInv { s with blk := b', idx := 0, prev := s.blk, log := s.log ++ p.phiEntries bt s.blk s.log }
      (p.ghostEnter bt s.blk s.log g) := by
  have hlt : s.blk < b' := (p.wfPlace_block hwf hb).1 b' hb'
  obtain ⟨_, _, hnd, hdb, _, _⟩ := p.wfPlace_block hwf hbt
  have hpnd : bt.phis.Nodup := (List.nodup_append.1 hnd).1
  have hdbφ : ∀ φ ∈ bt.phis, p.defBlk φ = b' := fun φ hφ => hdb φ (List.mem_append_left _ hφ)
  have hundef : ∀ φ ∈ bt.phis, lookup s.log φ = none := by
    intro φ hφ
    cases h : lookup s.log φ with
    | none => rfl
    | some _ =>
      have := p.before_le (hI.before φ (by simp [Defined, h]))
      have := hdbφ φ hφ
      omega
  have horgφ : ∀ φ ∈ bt.phis, g.org φ = none := by
    intro φ hφ
    cases h : g.org φ with
    | none => rfl
    | some a => have := hI.orgDef φ a h; simp [Defined, hundef φ hφ] at this
  have hlk : ∀ v, lookup (s.log ++ p.phiEntries bt s.blk s.log) v =
      if v ∈ bt.phis then (p.phiEdge bt s.blk v).bind (lookup s.log) else lookup s.log v := by
    intro v
    rw [p.lookup_phiEntries hpnd]
    by_cases hv : v ∈ bt.phis
    · simp [hv, hundef v hv, p.phiVal_eq]
    · simp [hv]
  have hgo : ∀ v, (p.ghostEnter bt s.blk s.log g).org v =
      if v ∈ bt.phis then (p.phiEdge bt s.blk v).bind (fun c => if (lookup s.log c).isSome then g.org c else none)
      else g.org v := by
    intro v
    unfold Prog.ghostEnter
    by_cases hv : v ∈ bt.phis
    · simp only [List.contains_iff_mem, hv, ↓reduceIte]
      cases hc : p.phiEdge bt s.blk v with
      | none => simp [horgφ v hv]
      | some c =>
        by_cases hd : (lookup s.log c).isSome
        · simp [hd]
        · simp [hd, horgφ v hv]
    · simp [hv]
  have hdef : ∀ v, Defined s.log v → Defined (s.log ++ p.phiEntries bt s.blk s.log) v :=
    fun v h => defined_append _ h
  -- What a Phi of the block is, when it is some event.
  have hphi : ∀ v a, v ∈ bt.phis → (p.ghostEnter bt s.blk s.log g).org v = some a →
      ∃ c, p.phiEdge bt s.blk v = some c ∧ Defined s.log c ∧ g.org c = some a := by
    intro v a hv h
    rw [hgo, ite_eq_left hv] at h
    cases hc : p.phiEdge bt s.blk v with
    | none => simp [hc] at h
    | some c =>
      rw [hc] at h
      by_cases hd : (lookup s.log c).isSome
      · simp only [Option.bind_some, hd, ↓reduceIte] at h
        exact ⟨c, rfl, hd, h⟩
      · simp [hd] at h
  refine
    { blk := ⟨bt, hbt, Nat.zero_le _⟩
      ret := hI.ret
      before := ?_
      orgDef := ?_
      orgOrigin := ?_
      heapNil := ?_
      orgSome := ?_
      orgNone := ?_
      agree := ?_
      phiNone := ?_
      mono := ?_
      clean := fun a h => (hI.clean a h).enter (p.mem_succsOf hb hb')
      orgNil := ?_
      guard := ?_
      phiRoot := ?_ }
  rotate_right 3
  · intro v hv h
    by_cases hvp : v ∈ bt.phis
    · unfold Defined at hv
      rw [hlk, ite_eq_left hvp] at hv ⊢
      cases hc : p.phiEdge bt s.blk v with
      | none => simp [hc] at hv
      | some c =>
        rw [hc] at hv
        have hd : (lookup s.log c).isSome = true := by simpa using hv
        rw [hgo, ite_eq_left hvp, hc] at h
        simp only [Option.bind_some, hd, ↓reduceIte] at h
        exact hI.orgNil c hd h
    · unfold Defined at hv
      rw [hlk, ite_eq_right hvp] at hv ⊢
      rw [hgo, ite_eq_right hvp] at h
      exact hI.orgNil v hv h
  · intro v h
    -- The value checked is defined before the block, so it is none of its Phis.
    have hkeep : ∀ u, lookup s.log v = some u → lookup (s.log ++ p.phiEntries bt s.blk s.log) v = some u := by
      intro u hu
      have hvp : v ∉ bt.phis := by
        intro hm
        have := p.before_le (hI.before v (by simp [Defined, hu]))
        have := hdbφ v hm
        omega
      rw [hlk, ite_eq_right hvp]
      exact hu
    rcases p.nonNilAt_enter hwf (p.mem_succsOf hb hb') h with h' | ⟨bt', hbt', hnn⟩
    · obtain ⟨u, hu, hne⟩ := hI.guard v h'
      exact ⟨u, hkeep u hu, hne⟩
    · rw [hbt] at hbt'
      cases hbt'
      simp only [Block.admits, hnn] at hadm
      cases hu : lookup s.log v with
      | none => simp [hu] at hadm
      | some u =>
        simp only [hu, Option.any_some, bne_iff_ne, ne_eq] at hadm
        exact ⟨u, hkeep u hu, hadm⟩
  · intro v ψ f hv hψ
    by_cases hvp : v ∈ bt.phis
    · -- A Phi of the block takes an edge, which is a value of its root.
      obtain ⟨edges, hop, _⟩ := (p.wfPlace_block hwf hbt).2.2.2.2.1 v hvp
      rw [p.phiOf_phi hop, Option.some.injEq] at hψ
      subst hψ
      cases f with
      | zero => rfl
      | succ k =>
        simp only [Prog.rootOfF]
        cases hr : p.rootPhi v with
        | none => rfl
        | some r =>
          simp only
          have hrk : p.rootOfF k r ∉ bt.phis := by
            intro hm
            have := hdbφ _ hm
            have := hdbφ v hvp
            have := p.defBlk_rootOfF hwf k r
            have := p.defBlk_rootPhi hwf hr
            omega
          rw [hgo (p.rootOfF k r), ite_eq_right hrk]
          unfold Defined at hv
          rw [hlk, ite_eq_left hvp] at hv
          cases hc : p.phiEdge bt s.blk v with
          | none => simp [hc] at hv
          | some c =>
            rw [hc] at hv
            have hd : (lookup s.log c).isSome = true := by simpa using hv
            rw [hgo v, ite_eq_left hvp, hc]
            simp only [Option.bind_some, hd, ↓reduceIte]
            obtain ⟨edges', hop', hce⟩ := p.phiEdge_spec hc
            obtain ⟨edges'', hop'', _, hall⟩ := p.rootPhi_spec hr
            rw [hop'] at hop''
            cases hop''
            rw [hI.org_phiOf hd (hall c hce)]
            exact hI.phiRoot c r k hd (hall c hce)
    · unfold Defined at hv
      rw [hlk, ite_eq_right hvp] at hv
      have h1 := p.defBlk_phiOf hwf hψ
      have h2 := p.before_le (hI.before v hv)
      have h3 := p.defBlk_rootOfF hwf f ψ
      have hψp : ψ ∉ bt.phis := by
        intro hm; have := hdbφ ψ hm; omega
      have hrp : p.rootOfF f ψ ∉ bt.phis := by
        intro hm; have := hdbφ _ hm; omega
      rw [hgo ψ, ite_eq_right hψp, hgo (p.rootOfF f ψ), ite_eq_right hrp]
      exact hI.phiRoot v ψ f hv hψ
  · intro v hv
    unfold Defined at hv
    rw [hlk] at hv
    by_cases hvp : v ∈ bt.phis
    · exact Or.inr ⟨hdbφ v hvp, bt, hbt, Or.inl hvp⟩
    · simp only [hvp, ↓reduceIte] at hv
      exact Or.inl (Nat.lt_of_le_of_lt (p.before_le (hI.before v hv)) hlt)
  · intro v a h
    by_cases hvp : v ∈ bt.phis
    · obtain ⟨c, hc, hd, _⟩ := hphi v a hvp h
      unfold Defined
      rw [hlk, ite_eq_left hvp, hc]
      simpa [Defined] using hd
    · rw [hgo, ite_eq_right hvp] at h
      exact hdef v (hI.orgDef v a h)
  · intro v a h
    by_cases hvp : v ∈ bt.phis
    · obtain ⟨c, _, _, hca⟩ := hphi v a hvp h
      exact hdef a (hI.orgOrigin c a hca)
    · rw [hgo, ite_eq_right hvp] at h
      exact hdef a (hI.orgOrigin v a h)
  · intro a ha
    exact hI.heapNil a (fun h => ha (hdef a h))
  · intro v o h
    by_cases hvp : v ∈ bt.phis
    · obtain ⟨c, hc, _, hco⟩ := hphi v o hvp h
      obtain ⟨edges, hop, hce⟩ := p.phiEdge_spec hc
      have hos := hI.orgSome c o hco
      have hnn : p.isNil c = false := by
        cases hn : p.isNil c with
        | false => rfl
        | true => rw [p.sources_nil hn] at hos; simp at hos
      exact p.sources_step hwf (p.lt_of_phi hop) (p.phi_evNext hop hce hnn) hos
    · rw [hgo, ite_eq_right hvp] at h
      exact hI.orgSome v o h
  · intro v hv h
    by_cases hvp : v ∈ bt.phis
    · unfold Defined at hv
      rw [hlk, ite_eq_left hvp] at hv
      cases hc : p.phiEdge bt s.blk v with
      | none => simp [hc] at hv
      | some c =>
        rw [hc] at hv
        have hd : (lookup s.log c).isSome = true := by simpa using hv
        rw [hgo, ite_eq_left hvp, hc] at h
        simp only [Option.bind_some, hd, ↓reduceIte] at h
        obtain ⟨edges, hop, hce⟩ := p.phiEdge_spec hc
        exact p.mayNil_step hwf (p.lt_of_phi hop) (p.phi_nilNext hop hce) (hI.orgNone c hd h)
    · unfold Defined at hv
      rw [hlk, ite_eq_right hvp] at hv
      rw [hgo, ite_eq_right hvp] at h
      exact hI.orgNone v hv h
  · intro v o h
    by_cases hvp : v ∈ bt.phis
    · obtain ⟨c, hc, _, _⟩ := hphi v o hvp h
      obtain ⟨edges, hop, _⟩ := p.phiEdge_spec hc
      unfold Prog.den
      rw [p.phiOf_phi hop]
      exact h
    · rw [hgo, ite_eq_right hvp] at h
      have hvd := hI.orgDef v o h
      have hag := hI.agree v o h
      unfold Prog.den at hag ⊢
      cases hψ : p.phiOf v with
      | none => rw [hψ] at hag; exact hag
      | some ψ =>
        rw [hψ] at hag
        have h1 := p.defBlk_phiOf hwf hψ
        have h2 := p.before_le (hI.before v hvd)
        have hψp : ψ ∉ bt.phis := by
          intro hm; have := hdbφ ψ hm; omega
        simp only
        rw [hgo, ite_eq_right hψp]
        exact hag
  · intro v ψ hv h hψ
    by_cases hvp : v ∈ bt.phis
    · obtain ⟨edges, hop, _⟩ := (p.wfPlace_block hwf hbt).2.2.2.2.1 v hvp
      rw [p.phiOf_phi hop, Option.some.injEq] at hψ
      subst hψ
      exact h
    · unfold Defined at hv
      rw [hlk, ite_eq_right hvp] at hv
      rw [hgo, ite_eq_right hvp] at h
      have h1 := p.defBlk_phiOf hwf hψ
      have h2 := p.before_le (hI.before v hv)
      have hψp : ψ ∉ bt.phis := by
        intro hm; have := hdbφ ψ hm; omega
      rw [hgo, ite_eq_right hψp]
      exact hI.phiNone v ψ hv h hψ
  · intro v a u hc h hu hok
    by_cases hvp : v ∈ bt.phis
    · obtain ⟨c, hcv, _, hca⟩ := hphi v a hvp h
      rw [hlk, ite_eq_left hvp, hcv] at hu
      exact hI.mono c a u hc hca hu hok
    · rw [hlk, ite_eq_right hvp] at hu
      rw [hgo, ite_eq_right hvp] at h
      exact hI.mono v a u hc h hu hok

/-- Every run keeps `GInv`. -/
theorem Prog.GInv.step (hwf : p.wfPlace = true) {s t : St} {g : Ghost} (hI : p.GInv s g) (ht : t ∈ p.step s) :
    p.GInv t (p.gstep s t g) := by
  obtain ⟨blk, hb, _⟩ := hI.blk
  cases hx : blk.instrs[s.idx]? with
  | some x =>
    obtain ⟨log', hlog, rfl⟩ := p.step_instr hwf hb hx ht
    rw [p.gstep_instr hb hx]
    exact hI.exec_step hwf hb hx hlog
  | none =>
    obtain ⟨b', bt, hb', hbt, hadm, rfl⟩ := p.step_end hwf hb hx hI.ret ht
    rw [p.gstep_end hb hx hbt]
    exact hI.enter hwf hb hb' hbt hadm

theorem GReach.ginv {p : Prog} (hwf : p.wfPlace = true) {s : St} {g : Ghost} (h : GReach p s g) : p.GInv s g := by
  induction h with
  | init iv orc => exact Prog.GInv.init hwf iv orc
  | step _ ht ih => exact ih.step hwf ht

end ginvEnter

section ghostCall

variable {p : Prog}

theorem Prog.ghostCall_org {x v : Nat} (hv : v ≠ x) (log' : Log Val) (g : Ghost) :
    (p.ghostCall x log' g).org v = g.org v := by
  unfold Prog.ghostCall
  split
  · simp [upd, hv]
  · split
    · rfl
    · split
      · split
        · split <;> simp [upd, hv]
        · simp [upd, hv]
      · split
        · simp [upd, hv]
        · split
          · simp [upd, hv]
          · rfl
  · rfl

/-- What a call does to the state of the events: nothing, `Event.Ctx` on one,
or a new one. -/
theorem Prog.ghostCall_cases (x : Nat) (log' : Log Val) (g : Ghost) :
    ((p.ghostCall x log' g).heap = g.heap ∧ (p.ghostCall x log' g).clean = g.clean) ∨
    (∃ ei y fresh e a, p.ops[x]? = some (.call ei (some y) fresh) ∧ catalog[ei]? = some e ∧
      e.keepsEvent = true ∧ e.effect = .setsSlot true ∧ g.org y = some a ∧
      (p.ghostCall x log' g).heap = upd g.heap a ((e.results fresh (g.heap a)).getD (g.heap a)) ∧
      (p.ghostCall x log' g).clean = if fresh then upd g.clean a false else g.clean) ∨
    (∃ w, (p.ghostCall x log' g).heap = upd g.heap x w ∧ (p.ghostCall x log' g).clean = upd g.clean x true) := by
  cases hop : p.ops[x]? with
  | none => left; simp [Prog.ghostCall, hop]
  | some op =>
    cases op
    case call ei recv fresh =>
      cases he : catalog[ei]? with
      | none => left; simp [Prog.ghostCall, hop, he]
      | some e =>
        have hrest : ∀ g' : Ghost, g' = (if e.effect = .returnsNil then { g with org := upd g.org x none }
              else if (lookup log' x).isSome then
                { org := upd g.org x (some x), heap := upd g.heap x ((lookup log' x).getD .nil),
                  clean := upd g.clean x true }
              else g) →
            (g'.heap = g.heap ∧ g'.clean = g.clean) ∨ (∃ w, g'.heap = upd g.heap x w ∧ g'.clean = upd g.clean x true) := by
          intro g' hg
          subst hg
          by_cases hn : e.effect = .returnsNil
          · left; simp [hn]
          · by_cases hd : (lookup log' x).isSome
            · right; exact ⟨(lookup log' x).getD .nil, by simp [hn, hd], by simp [hn, hd]⟩
            · left; simp [hn, hd]
        cases recv with
        | none =>
          rcases hrest (p.ghostCall x log' g) (by simp only [Prog.ghostCall, hop, he]) with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        | some y =>
          cases hk : e.keepsEvent with
          | false =>
            rcases hrest (p.ghostCall x log' g) (by simp only [Prog.ghostCall, hop, he, hk]) with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inr h)
          | true =>
            cases hya : g.org y with
            | none => left; simp [Prog.ghostCall, hop, he, hk, hya]
            | some a =>
              by_cases hs : e.effect = .setsSlot true
              · right; left
                exact ⟨ei, y, fresh, e, a, rfl, he, hk, hs, hya,
                  by simp [Prog.ghostCall, hop, he, hk, hya, hs], by simp [Prog.ghostCall, hop, he, hk, hya, hs]⟩
              · left; simp [Prog.ghostCall, hop, he, hk, hya, hs]
    all_goals left; simp [Prog.ghostCall, hop]

/-- A call leaves the state of `a` alone, unless it makes `a` or is `Event.Ctx`
on it. -/
theorem Prog.ghostCall_heap {x a : Nat} (hax : a ≠ x) (log' : Log Val) (g : Ghost)
    (hno : ∀ ei y fresh e, p.ops[x]? = some (.call ei (some y) fresh) → catalog[ei]? = some e →
      e.keepsEvent = true → e.effect = .setsSlot true → g.org y ≠ some a) :
    (p.ghostCall x log' g).heap a = g.heap a ∧ (p.ghostCall x log' g).clean a = g.clean a := by
  rcases p.ghostCall_cases x log' g with ⟨h1, h2⟩ | ⟨ei, y, fresh, e, a', hop, he, hk, hs, hya, h1, h2⟩ | ⟨w, h1, h2⟩
  · rw [h1, h2]; exact ⟨rfl, rfl⟩
  · have : a ≠ a' := by rintro rfl; exact hno ei y fresh e hop he hk hs hya
    rw [h1, h2]
    cases fresh <;> simp [upd, this]
  · rw [h1, h2]; simp [upd, hax]

/-- The call that makes `x` gives it a clean state, or leaves it as it was. -/
theorem Prog.ghostCall_self {s : St} {g : Ghost} (hI : p.GInv s g) {x : Nat} (hxu : ¬ Defined s.log x)
    (log' : Log Val) :
    (p.ghostCall x log' g).clean x = true ∨ (p.ghostCall x log' g).heap x = g.heap x := by
  rcases p.ghostCall_cases x log' g with ⟨h1, _⟩ | ⟨ei, y, fresh, e, a', _, _, _, _, hya, h1, _⟩ | ⟨w, _, h2⟩
  · right; rw [h1]
  · right
    have : x ≠ a' := by rintro rfl; exact hxu (hI.orgOrigin y _ hya)
    rw [h1]; simp [upd, this]
  · left; rw [h2]; simp [upd]

end ghostCall

end ZerologLintCtx
