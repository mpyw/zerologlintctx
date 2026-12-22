import ZerologLintCtx.Memory

/-!
# A deferred closure reads what the run left at the return

A closure that is only deferred runs at each return after the `defer`
(`Prog.step`), and the tracer reads a captured variable in its body by the walk
back from those returns, along the paths that pass the `defer`
(`Prog.deferredOut`, `walkDeferred`, `store.go:1980`).

`DeferInv` is what a run owes that walk: for each `defer` that ran, what the
last store to each cell left is among what the walk along the paths through
the `defer` finds from where the run is in the function. A step keeps it, and
at the return it gives `MemInv` at the entry of the body (`RunInv.pop`).
-/

namespace ZerologLintCtx

open Verdict

/-! ## Where an instruction is -/

theorem Prog.pointOf_instr {p : Prog} {x b i : Nat} (h : p.pointOf x = some (b, i)) :
    ∃ blk, p.blocks[b]? = some blk ∧ blk.instrs[i]? = some x := by
  unfold Prog.pointOf at h
  obtain ⟨b', -, hb'⟩ := List.exists_of_findSome?_eq_some h
  cases hblk : p.blocks[b']? with
  | none => simp [hblk] at hb'
  | some blk =>
    simp only [hblk, Option.bind_some, Option.map_eq_some_iff] at hb'
    obtain ⟨i', hi', hbi⟩ := hb'
    simp only [Prod.mk.injEq] at hbi
    obtain ⟨rfl, rfl⟩ := hbi
    refine ⟨blk, hblk, ?_⟩
    obtain ⟨hlt, heq, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hi'
    rw [List.getElem?_eq_getElem hlt]
    simpa using heq

/-- Two instructions at one point are one. -/
theorem Prog.pointOf_inj {p : Prog} {x y b i : Nat} {blk : Block} (hb : p.blocks[b]? = some blk)
    (hy : blk.instrs[i]? = some y) (hx : p.pointOf x = some (b, i)) : x = y := by
  obtain ⟨blk', hb', hx'⟩ := Prog.pointOf_instr hx
  rw [hb] at hb'
  cases hb'
  rw [hy] at hx'
  exact (Option.some.inj hx').symm

/-! ## Lists that `closeIter` keeps -/

theorem foldl_addNew_mem {xs : List Nat} :
    ∀ {l : List Nat} {x : Nat},
      x ∈ xs.foldl (fun acc x => if x ∈ acc then acc else acc ++ [x]) l ↔ x ∈ l ∨ x ∈ xs := by
  induction xs with
  | nil => intro l x; simp
  | cons y ys ih =>
    intro l x
    simp only [List.foldl_cons]
    rw [ih]
    by_cases hy : y ∈ l
    · simp only [hy, ↓reduceIte, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inl h
        · subst h; exact Or.inl hy
        · exact Or.inr h
    · simp only [hy, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ((h | h) | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h

theorem mem_addNew {l xs : List Nat} {x : Nat} : x ∈ addNew l xs ↔ x ∈ l ∨ x ∈ xs := by
  unfold addNew
  exact foldl_addNew_mem

theorem mem_closeIter_of_mem {next : Nat → List Nat} :
    ∀ (f : Nat) {l : List Nat} {x : Nat}, x ∈ l → x ∈ closeIter next f l
  | 0, l, x, h => by simpa [closeIter] using h
  | f + 1, l, x, h => by
    simp only [closeIter]
    split
    · exact h
    · exact mem_closeIter_of_mem f (mem_addNew.2 (Or.inl h))

theorem closeIter_all {next : Nat → List Nat} {Q : Nat → Prop}
    (hstep : ∀ x, Q x → ∀ y ∈ next x, Q y) :
    ∀ (f : Nat) {l : List Nat}, (∀ x ∈ l, Q x) → ∀ y ∈ closeIter next f l, Q y
  | 0, l, hl, y, hy => hl y (by simpa [closeIter] using hy)
  | f + 1, l, hl, y, hy => by
    simp only [closeIter] at hy
    split at hy
    · exact hl y hy
    · refine closeIter_all hstep f (fun x hx => ?_) y hy
      rcases mem_addNew.1 hx with hx | hx
      · exact hl x hx
      · obtain ⟨u, hu, hxu⟩ := List.mem_flatMap.1 hx
        exact hstep u (hl u hu) x hxu

/-! ## The blocks after a `defer` -/

theorem Prog.afterClosed_self {p : Prog} {b : Nat} (h : p.afterClosed b = true) : b ∈ p.blocksAfter b := by
  unfold Prog.afterClosed at h
  simp only [Bool.and_eq_true, List.contains_iff_mem] at h
  exact h.1

theorem Prog.afterClosed_succ {p : Prog} {bd b t : Nat} {blk : Block} (h : p.afterClosed bd = true)
    (hb : b ∈ p.blocksAfter bd) (hblk : p.blocks[b]? = some blk) (ht : t ∈ blk.succs) :
    t ∈ p.blocksAfter bd := by
  unfold Prog.afterClosed at h
  simp only [Bool.and_eq_true] at h
  have := (List.all_eq_true.1 h.2) b hb
  simp only [hblk, Option.map_some, Option.getD_some] at this
  simpa using (List.all_eq_true.1 this) t ht

/-- A block after `b` is in the function when `b` is, and in a body when `b` is. -/
theorem Prog.cloOf_blocksAfter {p : Prog} (hwf : p.wf = true) {b c : Nat} (hc : c ∈ p.blocksAfter b) :
    p.cloOf c = p.cloOf b := by
  unfold Prog.blocksAfter at hc
  refine closeIter_all (Q := fun x => p.cloOf x = p.cloOf b) ?_ _ ?_ c hc
  · intro x hx y hy
    cases hbx : p.blocks[x]? with
    | none => simp [hbx] at hy
    | some blk =>
      simp only [hbx, Option.map_some, Option.getD_some] at hy
      rw [Prog.wf_succ_clo hwf hbx hy, ← hx]
      simp [Prog.cloOf, hbx]
  · intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    rfl

/-- The top of a block of the function is what the blocks before it hold,
whatever the walk from a call goes on from. -/
theorem Prog.topOfW_main {gd : Guards} {p : Prog} {P : Place} {E : List (List Out)} {top : Nat → List Out}
    {b : Nat} (hc : p.cloOf b = false) : p.topOfW gd P E top b = p.topMain gd E b := by
  unfold Prog.cloOf at hc
  cases hb : p.blocks[b]? with
  | none => simp [Prog.topOfW, Prog.topMain, hb]
  | some blk =>
    simp only [hb, Option.any_some] at hc
    simp [Prog.topOfW, hb, hc]

/-! ## Cells and what a walk finds -/

/-- What the last store to each cell of the place `P` left is in `outs`, or
nothing was written there and the zero value is. -/
def Cells (p : Prog) (s : St) (P : Place) (outs : List Out) : Prop :=
  ∀ l, P.Denotes s.iv s.inst l →
    (∃ c, lastWrite s.mem l = some c ∧ Out.val c.src ∈ outs) ∨
    (lastWrite s.mem l = none ∧ p.zeroOf P ∈ outs)

theorem Cells.mono {p : Prog} {s : St} {P : Place} {outs outs' : List Out} (h : Cells p s P outs)
    (hs : ∀ o ∈ outs, o ∈ outs') : Cells p s P outs' := by
  intro l hD
  rcases h l hD with ⟨c, hc, ho⟩ | ⟨hn, ho⟩
  · exact Or.inl ⟨c, hc, hs _ ho⟩
  · exact Or.inr ⟨hn, hs _ ho⟩

theorem Cells.congr {p : Prog} {s t : St} {P : Place} {outs : List Out} (h : Cells p s P outs)
    (hm : t.mem = s.mem) (hi : t.inst = s.inst) (hv : t.iv = s.iv) : Cells p t P outs := by
  intro l hD
  rw [hm]
  rw [hv, hi] at hD
  exact h l hD

theorem MemAt.cells {p : Prog} {s : St} {b i : Nat} (h : MemAt p s b i) (hei : s.einst = s.inst)
    {P : Place} {E : List (List Out)}
    (hP : P ∈ p.loadPlaces) (hE : p.table Guards.real P = some E) : Cells p s P (p.outAt Guards.real P E b i) :=
  fun l hD => h P E l hP hE (by rw [hei]; exact hD)

/-- A variable that is made: what the walk finds past it is what it finds from
before it, with the walk ending there for the variable itself. -/
theorem Cells.root {p : Prog} {s : St} (h : RunInv p s) {x : Nat} (hop : p.ops[x]? = some (.root true))
    {P : Place} {outs : List Out} (hc : Cells p s P outs) :
    Cells p { s with log := s.log ++ [(x, .nil)], inst := (x, s.fresh) :: s.inst, fresh := s.fresh + 1, idx := s.idx + 1 }
      P ((p.effG Guards.real P x).apply outs) := by
  intro l hD
  show _ ∨ _
  by_cases hr : P.root = x
  · obtain ⟨hlr, hio, hm⟩ := hD
    have hio' : instOf ((x, s.fresh) :: s.inst) P.root = some s.fresh := by rw [hr]; exact instOf_cons_self
    have hobj : l.obj = s.fresh := by
      have : some s.fresh = some l.obj := hio'.symm.trans hio
      exact (Option.some.inj this).symm
    have hnone : lastWrite s.mem l = none := by
      cases hlw : lastWrite s.mem l with
      | none => rfl
      | some c =>
        obtain ⟨hc, hcl⟩ := lastWrite_obj hlw
        have := h.log.memFresh c hc
        rw [hcl, hobj] at this
        omega
    refine Or.inr ⟨hnone, ?_⟩
    have hz : p.zeroOf P = .zero P.root := by simp [Prog.zeroOf, hr, hop]
    rw [Prog.effG_real_root_self hop hr, hz, hr]
    simp [Eff.apply]
  · have hio : instOf ((x, s.fresh) :: s.inst) P.root = instOf s.inst P.root := instOf_cons_ne hr
    have hD' : P.Denotes s.iv s.inst l := ⟨hD.1, hio ▸ hD.2.1, hD.2.2⟩
    rw [Prog.effG_real_root_ne hop hr]
    exact hc l hD'

/-- A store: the cell it writes holds it, and what the walk finds past it has it. -/
theorem Cells.store {p : Prog} {s : St} (hwf : p.wf = true) {x a v : Nat}
    (hop : p.ops[x]? = some (.store a v)) {l : Loc} {orc' : List Nat} {w : Val}
    (hev : p.evalAddr s.iv s.inst p.ops.length a s.orc = some (l, orc'))
    {P : Place} (hP : P ∈ p.loadPlaces) {outs : List Out} (hc : Cells p s P outs) :
    Cells p { s with mem := ⟨l, w, v⟩ :: s.mem, orc := orc', idx := s.idx + 1 } P
      ((p.effG Guards.real P x).apply outs) := by
  obtain ⟨S, hS, hSD⟩ := Prog.evalAddr_denotes p s.iv s.inst _ a s.orc l orc' hev
  have hpl : p.place a = some S := hS
  have hSP : S ∈ p.storePlaces := Prog.mem_storePlaces hop hpl
  intro l' hD
  have heff : p.effG Guards.real P x = match Place.cover S P with
      | .none => .skip | .may => .may v | .must => .must v := by
    unfold Prog.effG
    rw [hop]
    simp only [hpl]
    rfl
  have hD' : P.Denotes s.iv s.inst l' := hD
  show _ ∨ _
  rw [heff]
  by_cases hll : l' = l
  · subst hll
    have hne := Place.cover_ne_none hSD hD'
    have hlw : lastWrite (⟨l', w, v⟩ :: s.mem) l' = some ⟨l', w, v⟩ := by
      simp [lastWrite]
    refine Or.inl ⟨⟨l', w, v⟩, hlw, ?_⟩
    cases hc : Place.cover S P with
    | none => exact absurd hc hne
    | may => simp [Eff.apply, Out.mem_union]
    | must => simp [Eff.apply]
  · have hlw : lastWrite (⟨l, w, v⟩ :: s.mem) l' = lastWrite s.mem l' := by
      simp [lastWrite, Ne.symm hll]
    rw [hlw]
    have hold := hc l' hD'
    cases hcv : Place.cover S P with
    | none => exact hold
    | may =>
      rcases hold with ⟨c, hc', ho⟩ | ⟨hn, ho⟩
      · exact Or.inl ⟨c, hc', by simp [Eff.apply, Out.mem_union, ho]⟩
      · exact Or.inr ⟨hn, by simp [Eff.apply, Out.mem_union, ho]⟩
    | must =>
      exfalso
      have hle : S.path.length ≤ P.path.length := Place.cover_must_len hcv
      rcases Prog.wf_cover hwf hSP hP with hl | hn
      · exact hll (Place.cover_must_eq (Nat.le_antisymm hle hl) hcv hSD hD').symm
      · rw [hcv] at hn; cases hn

/-! ## The walk along the paths through a `defer` -/

/-- What the walk along the paths through the `defer` at `(bd, id)` finds from
the point `(b, i)`, where `T` is what it finds at the top of `bd`. Past the
`defer` in its block, it is the walk from the top of that block. -/
def Prog.dOutAt (p : Prog) (P : Place) (D : List (List Out)) (T : List Out) (bd id b i : Nat) : List Out :=
  match p.blocks[b]? with
  | none => []
  | some blk =>
    if b = bd ∧ id < i then p.walkFrom Guards.real P blk.instrs i T
    else p.walkFrom Guards.real P blk.instrs i (p.dTop (p.blocksAfter bd) D b)

theorem Prog.dOutAt_succ {p : Prog} {P : Place} {D : List (List Out)} {T : List Out} {bd id b i x : Nat}
    {blk : Block} (hb : p.blocks[b]? = some blk) (hx : blk.instrs[i]? = some x) (hne : ¬ (b = bd ∧ i = id)) :
    p.dOutAt P D T bd id b (i + 1) = (p.effG Guards.real P x).apply (p.dOutAt P D T bd id b i) := by
  unfold Prog.dOutAt
  simp only [hb]
  by_cases h1 : b = bd ∧ id < i + 1
  · have h2 : b = bd ∧ id < i := ⟨h1.1, by have := h1.2; have : i ≠ id := fun h => hne ⟨h1.1, h⟩; omega⟩
    simp only [h1, h2, and_self, ↓reduceIte]
    exact Prog.walkFrom_succ _ hx
  · have h2 : ¬ (b = bd ∧ id < i) := fun h => h1 ⟨h.1, by omega⟩
    simp only [h1, h2, ↓reduceIte]
    exact Prog.walkFrom_succ _ hx

theorem Prog.dFix_stable {p : Prog} {P : Place} {T : List Out} {bd : Nat} {F : List Nat} :
    ∀ (f : Nat) (D D' : List (List Out)), p.dFix Guards.real P bd T F f D = some D' →
      p.dStable Guards.real P bd T F D' = true := by
  intro f
  induction f with
  | zero => intro D D' h; simp [Prog.dFix] at h
  | succ f ih =>
    intro D D' h
    unfold Prog.dFix at h
    by_cases hs : p.dStable Guards.real P bd T F D = true
    · simp only [hs, ↓reduceIte, Option.some.injEq] at h
      subst h; exact hs
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
      exact ih _ _ h

/-- What the walk from the end of a block finds is in the table, from any point
at or past its end. -/
theorem Prog.dOutAt_end {p : Prog} {P : Place} {D : List (List Out)} {T : List Out} {bd id b i : Nat}
    {blk : Block} (hD : p.dTable Guards.real P bd T = some D) (hb : p.blocks[b]? = some blk)
    (hi : blk.instrs.length ≤ i) (hid : b = bd → id < i) {o : Out} (ho : o ∈ p.dOutAt P D T bd id b i) :
    o ∈ D.getD b [] := by
  have hs := Prog.dFix_stable _ _ _ hD
  have hlt : b < p.blocks.length := (List.getElem?_eq_some_iff.1 hb).1
  have hend : o ∈ p.dEnd Guards.real P bd T (p.blocksAfter bd) D b := by
    unfold Prog.dOutAt at ho
    unfold Prog.dEnd
    simp only [hb] at ho ⊢
    by_cases hbd : b = bd
    · have h1 : b = bd ∧ id < i := ⟨hbd, hid hbd⟩
      simp only [h1, and_self, ↓reduceIte] at ho
      simp only [hbd, ↓reduceIte]
      subst hbd
      rwa [Prog.walkFrom_ge _ i hi] at ho
    · have h1 : ¬ (b = bd ∧ id < i) := fun h => hbd h.1
      simp only [h1, ↓reduceIte] at ho
      simp only [hbd, ↓reduceIte]
      rwa [Prog.walkFrom_ge _ i hi] at ho
  unfold Prog.dStable at hs
  have := (List.all_eq_true.1 hs) b (List.mem_range.2 hlt)
  simpa using (List.all_eq_true.1 this) o hend

theorem Prog.mem_dTop {p : Prog} {bd t q : Nat} {D : List (List Out)} {bt : Block}
    (hbt : p.blocks[t]? = some bt) (hq : q ∈ bt.preds) (hqa : q ∈ p.blocksAfter bd)
    {o : Out} (ho : o ∈ D.getD q []) : o ∈ p.dTop (p.blocksAfter bd) D t := by
  unfold Prog.dTop
  simp only [hbt]
  have hqa' : (p.blocksAfter bd).contains q = true := List.contains_iff_mem.2 hqa
  have : ∀ (l : List Nat), q ∈ l →
      o ∈ l.foldr (fun q acc => if (p.blocksAfter bd).contains q then Out.union (D.getD q []) acc else acc) [] := by
    intro l
    induction l with
    | nil => intro h; simp at h
    | cons r l ih =>
      intro h
      simp only [List.foldr_cons]
      rcases List.mem_cons.1 h with rfl | h
      · simp only [hqa', ↓reduceIte, Out.mem_union]
        exact Or.inl ho
      · split
        · exact Out.mem_union.2 (Or.inr (ih h))
        · exact ih h
  exact this _ hq

/-! ## What a run owes the walk of each `defer` that ran -/

/-- Where the run is in the function: where it comes back to, in the body of a
closure. -/
def St.fpt (s : St) : Nat × Nat :=
  match s.ret with
  | some f => (f.blk, f.idx)
  | none => (s.blk, s.idx)

/-- What a run at the point `(b, i)` of the function owes the walk along the
paths through the `defer` at `(bd, id)`: the point is after the `defer`, and
what each cell holds is among what that walk finds. -/
def DAt (p : Prog) (s : St) (bd id b i : Nat) : Prop :=
  b ∈ p.blocksAfter bd ∧
  ∀ (P : Place) (E D : List (List Out)), P ∈ p.loadPlaces → p.table Guards.real P = some E →
    p.dTable Guards.real P bd (p.topMain Guards.real E bd) = some D →
      Cells p s P (p.dOutAt P D (p.topMain Guards.real E bd) bd id b i)

/-- For each `defer` that ran, and that has not run its body yet. -/
structure DeferInv (p : Prog) (s : St) : Prop where
  defers : ∀ d ∈ s.defers, ∃ e bd id, p.ops[d.1]? = some (.deferFn e) ∧ p.pointOf d.1 = some (bd, id) ∧
    DAt p s bd id s.fpt.1 s.fpt.2

theorem DeferInv.init (p : Prog) (iv orc : List Nat) : DeferInv p (p.initSt iv orc) :=
  ⟨fun x hx => by simp [Prog.initSt] at hx⟩

theorem DAt.congr {p : Prog} {s t : St} {bd id b i : Nat} (h : DAt p s bd id b i) (hm : t.mem = s.mem)
    (hi : t.inst = s.inst) (hv : t.iv = s.iv) : DAt p t bd id b i :=
  ⟨h.1, fun P E D hP hE hD => (h.2 P E D hP hE hD).congr hm hi hv⟩

/-- A step that leaves memory, and where the run is in the function, as they are. -/
theorem DeferInv.same {p : Prog} {s t : St} (h : DeferInv p s) (hm : t.mem = s.mem) (hi : t.inst = s.inst)
    (hv : t.iv = s.iv) (hf : t.fpt = s.fpt) (hd : t.defers = s.defers) : DeferInv p t := by
  refine ⟨fun x hx => ?_⟩
  rw [hd] at hx
  obtain ⟨e, bd, id, hop, hpt, hA⟩ := h.defers x hx
  exact ⟨e, bd, id, hop, hpt, by rw [hf]; exact hA.congr hm hi hv⟩

/-- An instruction of the function that is not a `defer`, at `(b, i)`. -/
theorem DAt.advance {p : Prog} {s t : St} {bd id b i x xd e : Nat} {blk : Block} (h : DAt p s bd id b i)
    (hb : p.blocks[b]? = some blk) (hx : blk.instrs[i]? = some x)
    (hnd : ∀ e, p.ops[x]? ≠ some (.deferFn e))
    (hxd : p.ops[xd]? = some (.deferFn e)) (hpt : p.pointOf xd = some (bd, id))
    (htr : ∀ P outs, P ∈ p.loadPlaces → Cells p s P outs → Cells p t P ((p.effG Guards.real P x).apply outs)) :
    DAt p t bd id b (i + 1) := by
  have hne : ¬ (b = bd ∧ i = id) := by
    rintro ⟨rfl, rfl⟩
    have := Prog.pointOf_inj hb hx hpt
    subst this
    exact hnd e hxd
  refine ⟨h.1, fun P E D hP hE hD => ?_⟩
  rw [Prog.dOutAt_succ hb hx hne]
  exact htr P _ hP (h.2 P E D hP hE hD)

/-- An instruction that is not a `defer`. In the function, the run passes it, and
what the walk finds is what it does to the walk. In a body, which stores and
makes nothing, the run stays where it is in the function. -/
theorem DeferInv.instr {p : Prog} {s t : St} (h : DeferInv p s)
    {b : Block} {x : Nat} (hb : p.blocks[s.blk]? = some b) (hi : b.instrs[s.idx]? = some x)
    (hnd : ∀ e, p.ops[x]? ≠ some (.deferFn e)) (hd : t.defers = s.defers)
    (hmain : s.ret = none → t.fpt = (s.blk, s.idx + 1))
    (hbody : ∀ f, s.ret = some f → t.fpt = s.fpt ∧ t.mem = s.mem ∧ t.inst = s.inst ∧ t.iv = s.iv)
    (htr : ∀ P outs, P ∈ p.loadPlaces → Cells p s P outs → Cells p t P ((p.effG Guards.real P x).apply outs)) :
    DeferInv p t := by
  cases hret : s.ret with
  | some f =>
    obtain ⟨hf, hm, hin, hv⟩ := hbody f hret
    exact h.same hm hin hv hf hd
  | none =>
    refine ⟨fun y hy => ?_⟩
    rw [hd] at hy
    obtain ⟨e, bd, id, hop, hpt, hA⟩ := h.defers y hy
    have hfs : s.fpt = (s.blk, s.idx) := by simp [St.fpt, hret]
    rw [hfs] at hA
    rw [hmain hret]
    exact ⟨e, bd, id, hop, hpt, hA.advance hb hi hnd hop hpt htr⟩

/-- A step from the end of a block of the function to a block it leads to. -/
theorem DeferInv.block {p : Prog} {s t : St} (hwf : p.wf = true) (h : DeferInv p s) {b bt : Block} {k : Nat}
    (hb : p.blocks[s.blk]? = some b) (hi : b.instrs[s.idx]? = none) (hk : k ∈ b.succs)
    (hbt : p.blocks[k]? = some bt) (hm : t.mem = s.mem) (hin : t.inst = s.inst) (hv : t.iv = s.iv)
    (hd : t.defers = s.defers) (hret : s.ret = none) (hf : t.fpt = (k, 0)) : DeferInv p t := by
  refine ⟨fun y hy => ?_⟩
  rw [hd] at hy
  obtain ⟨e, bd, id, hop, hpt, hA⟩ := h.defers y hy
  have hfs : s.fpt = (s.blk, s.idx) := by simp [St.fpt, hret]
  rw [hfs] at hA
  rw [hf]
  refine ⟨e, bd, id, hop, hpt, ?_, fun P E D hP hE hD => ?_⟩
  · exact Prog.afterClosed_succ (Prog.wf_afterClosed hwf hop hpt) hA.1 hb hk
  · obtain ⟨bt', hbt', hpred⟩ := Prog.wf_succ hwf hb hk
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
    refine ((hA.2 P E D hP hE hD).congr hm hin hv).mono fun o ho => ?_
    have h1 := Prog.dOutAt_end hD hb hlen hid ho
    have h2 := Prog.mem_dTop (bd := bd) hbt hpred hA.1 h1
    have hn : ¬ (k = bd ∧ id < 0) := fun h => by omega
    simpa [Prog.dOutAt, hbt, hn, Prog.walkFrom] using h2

/-- A `defer`: what the walk along the paths through it finds just past it is
what the walk of the function finds there. -/
theorem DeferInv.defer {p : Prog} {s : St} (hwf : p.wf = true) (hR : RunInv p s) (h : DeferInv p s)
    {b : Block} {x e : Nat} (hb : p.blocks[s.blk]? = some b) (hi : b.instrs[s.idx]? = some x)
    (hop : p.ops[x]? = some (.deferFn e)) (hpt : p.pointOf x = some (s.blk, s.idx)) (hret : s.ret = none)
    (snap : List (Nat × Nat)) :
    DeferInv p { s with idx := s.idx + 1, defers := (x, snap) :: s.defers } := by
  have hnc : p.cloOf s.blk = false := hR.clo.1 hret
  have hbc : b.clo = false := by simpa [Prog.cloOf, hb] using hnc
  have hskip : ∀ P, p.effG Guards.real P x = .skip := fun P =>
    Prog.effG_skip (fun a v hh => by rw [hop] at hh; cases hh) (fun hh => by rw [hop] at hh; cases hh)
  have hfs : s.fpt = (s.blk, s.idx) := by simp [St.fpt, hret]
  have hft : ({ s with idx := s.idx + 1, defers := (x, snap) :: s.defers } : St).fpt = (s.blk, s.idx + 1) := by
    simp [St.fpt, hret]
  -- Just past the `defer` at `(s.blk, s.idx)`, the walk through it is the walk of the function.
  have past : ∀ (y e' : Nat), p.ops[y]? = some (.deferFn e') → p.pointOf y = some (s.blk, s.idx) →
      DAt p { s with idx := s.idx + 1, defers := (x, snap) :: s.defers } s.blk s.idx s.blk (s.idx + 1) := by
    intro y e' hy hpy
    refine ⟨Prog.afterClosed_self (Prog.wf_afterClosed hwf hy hpy), fun P E D hP hE hD => ?_⟩
    have hc := hR.mem.cell.cells (hR.einst hret) hP hE
    have heq : p.dOutAt P D (p.topMain Guards.real E s.blk) s.blk s.idx s.blk (s.idx + 1) =
        p.outAt Guards.real P E s.blk (s.idx + 1) := by
      simp [Prog.dOutAt, Prog.outAt, hb, Prog.topOf_main hb hbc]
    rw [heq, Prog.outAt_succ hb hi, hskip, Eff.apply]
    exact hc.congr rfl rfl rfl
  refine ⟨fun y hy => ?_⟩
  rw [hft]
  rcases List.mem_cons.1 hy with rfl | hy
  · exact ⟨e, s.blk, s.idx, hop, hpt, past x e hop hpt⟩
  · obtain ⟨e', bd, id, hop', hpt', hA⟩ := h.defers y hy
    rw [hfs] at hA
    by_cases hsame : s.blk = bd ∧ s.idx = id
    · obtain ⟨rfl, rfl⟩ := hsame
      exact ⟨e', s.blk, s.idx, hop', hpt', past y.1 e' hop' hpt'⟩
    · refine ⟨e', bd, id, hop', hpt', h.1 |> fun _ => ⟨hA.1, fun P E D hP hE hD => ?_⟩⟩
      rw [Prog.dOutAt_succ hb hi hsame, hskip, Eff.apply]
      exact (hA.2 P E D hP hE hD).congr rfl rfl rfl

/-! ## The body of a deferred closure runs at the return -/

theorem Prog.mem_deferredOut {p : Prog} {P : Place} {E : List (List Out)} {top : Nat → List Out}
    {x e bd id : Nat} (hop : p.ops[x]? = some (.deferFn e)) (hpt : p.pointOf x = some (bd, id))
    (hl : (p.inLoop P.root && (p.deferSites e).any (fun site => !p.cloOf site.1)) = false)
    {o : Out} (ho : o ∈ p.deferOut Guards.real P E top (bd, id)) : o ∈ p.deferredOut Guards.real P E top e := by
  have hsite : (bd, id) ∈ p.deferSites e := by
    unfold Prog.deferSites
    refine List.mem_filterMap.2 ⟨x, List.mem_range.2 (List.getElem?_eq_some_iff.1 hop).1, ?_⟩
    simp [hop, hpt]
  unfold Prog.deferredOut
  have hda : Guards.real.deferAtReturns = true := rfl
  have hcond : (Guards.real.loopDefer && p.inLoop P.root &&
      (p.deferSites e).any (fun site => !p.cloOf site.1)) = false := by
    have hld : Guards.real.loopDefer = true := rfl
    rw [hld, Bool.true_and]
    exact hl
  simp only [hcond, Bool.false_eq_true, ↓reduceIte]
  have : ∀ (l : List (Nat × Nat)), (bd, id) ∈ l →
      o ∈ l.foldr (fun site acc => Out.union (if Guards.real.deferAtReturns then
        p.deferOut Guards.real P E top site else p.siteOutW Guards.real P top site) acc) [] := by
    intro l
    induction l with
    | nil => intro h; simp at h
    | cons q l ih =>
      intro h
      simp only [List.foldr_cons, Out.mem_union]
      rcases List.mem_cons.1 h with rfl | h
      · exact Or.inl (by simpa [hda] using ho)
      · exact Or.inr (ih h)
  exact this _ hsite

theorem mem_foldr_union {α : Type} {r : α} {l : List α} {f : α → List Out} {o : Out} (hr : r ∈ l)
    (ho : o ∈ f r) : o ∈ l.foldr (fun r acc => Out.union (f r) acc) [] := by
  induction l with
  | nil => simp at hr
  | cons q l ih =>
    simp only [List.foldr_cons, Out.mem_union]
    rcases List.mem_cons.1 hr with rfl | hr
    · exact Or.inl ho
    · exact Or.inr (ih hr)

end ZerologLintCtx
