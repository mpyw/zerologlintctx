import ZerologLintCtx.Defer

/-!
# A closure that escapes

A closure that the function passes on, starts with `go`, or both calls and
defers may run at any point after it is made (`Prog.escRuns`). The tracer reads
a captured variable in its body by what reaches where the closure is made, and
every store after that point (`Prog.escOut`, `walkEscape`). `EscInv` is why
that is sound: from the point a closure is made on, what the last store to
each cell left is among what that walk finds. At the `mkClosure` it is
`MemInv`, a store after it is one the walk takes, and so is a variable made
again after it.
-/

namespace ZerologLintCtx

open Verdict

/-! ## The points after a closure is made, before a variable is made again -/

theorem Block.makesIn_succ {blk : Block} {r j i x : Nat} (hx : blk.instrs[i]? = some x) (hj : j ≤ i) :
    blk.makesIn r j (i + 1) = (blk.makesIn r j i || x == r) := by
  have hlt : i < blk.instrs.length := (List.getElem?_eq_some_iff.1 hx).1
  have hti : (blk.instrs.take i).length = i := by simp; omega
  unfold Block.makesIn
  rw [List.take_succ, hx]
  simp only [Option.toList_some]
  rw [List.drop_append_of_le_length (by omega)]
  by_cases hxr : x = r
  · subst hxr; simp
  · simp [hxr, Ne.symm hxr]

theorem Block.makesIn_ge {blk : Block} {r j i : Nat} (h : blk.instrs.length ≤ i) :
    blk.makesIn r j i = blk.makesIn r j blk.instrs.length := by
  unfold Block.makesIn
  rw [List.take_of_length_le h, List.take_of_length_le (Nat.le_refl _)]

theorem Block.makesIn_zero {blk : Block} {r j : Nat} : blk.makesIn r j 0 = false := by
  simp [Block.makesIn]

theorem Prog.fwdPt_next {p : Prog} {m : Nat × Nat} {r b i x : Nat} {blk : Block}
    (h : p.fwdPt m r b i = true) (hb : p.blocks[b]? = some blk) (hx : blk.instrs[i]? = some x) (hne : x ≠ r) :
    p.fwdPt m r b (i + 1) = true := by
  have hxr : (x == r) = false := by simpa using hne
  unfold Prog.fwdPt at *
  simp only [hb, Option.any_some, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    Bool.not_eq_true'] at *
  rcases h with ⟨⟨h1, h2⟩, h3⟩ | ⟨h1, h3⟩
  · exact Or.inl ⟨⟨h1, by omega⟩, by rw [Block.makesIn_succ hx (by omega), h3, hxr]; rfl⟩
  · exact Or.inr ⟨h1, by rw [Block.makesIn_succ hx (Nat.zero_le _), h3, hxr]; rfl⟩

theorem Prog.fwdPt_succ {p : Prog} {m : Nat × Nat} {r b i t : Nat} {blk : Block}
    (hc : p.fwdClosed m r = true) (h : p.fwdPt m r b i = true) (hb : p.blocks[b]? = some blk)
    (hlen : blk.instrs.length ≤ i) (ht : t ∈ blk.succs) : p.fwdPt m r t 0 = true := by
  unfold Prog.fwdClosed at hc
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
  have hF : t ∈ p.fwdBlocks m r := by
    unfold Prog.fwdPt at h
    simp only [hb, Option.any_some, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      Bool.not_eq_true'] at h
    rcases h with ⟨⟨rfl, -⟩, h3⟩ | ⟨h1, h3⟩
    · rcases hc.1 with h4 | h4
      · exfalso
        unfold Prog.makesAfter at h4
        rw [hb] at h4
        simp only [Option.any_some] at h4
        rw [← Block.makesIn_ge hlen, h3] at h4
        cases h4
      · have := (List.all_eq_true.1 h4) t (by simpa [Prog.succsOf, hb] using ht)
        simpa using this
    · have h4 := (List.all_eq_true.1 hc.2) b (by simpa using h1)
      simp only [Bool.or_eq_true] at h4
      rcases h4 with h4 | h4
      · exfalso
        unfold Prog.blockMakes at h4
        rw [hb] at h4
        simp only [Option.any_some] at h4
        have : blk.makesIn r 0 i = true := by
          rw [Block.makesIn_ge hlen]
          simpa [Block.makesIn] using h4
        rw [h3] at this
        cases this
      · have := (List.all_eq_true.1 h4) t (by simpa [Prog.succsOf, hb] using ht)
        simpa using this
  unfold Prog.fwdPt
  simp [hF, Block.makesIn_zero]

theorem Prog.fwdPt_made {p : Prog} {b i r : Nat} : p.fwdPt (b, i) r b (i + 1) = true := by
  unfold Prog.fwdPt
  cases hb : p.blocks[b]? with
  | none => simp
  | some blk => simp [Block.makesIn]

/-- The root of a place is a variable. -/
theorem Prog.placeOf_root {p : Prog} : ∀ {f y : Nat} {P : Place}, p.placeOf f y = some P →
    ∃ k, p.ops[P.root]? = some (.root k) := by
  intro f
  induction f with
  | zero => intro y P h; simp [Prog.placeOf] at h
  | succ f ih =>
    intro y P h
    unfold Prog.placeOf at h
    split at h
    · rename_i k hop
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨k, hop⟩
    · obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨k, hk⟩ := ih hq
      exact ⟨k, hk⟩
    · obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨k, hk⟩ := ih hq
      exact ⟨k, hk⟩
    · simp at h

theorem Prog.loadPlaces_root {p : Prog} {P : Place} (hP : P ∈ p.loadPlaces) :
    ∃ k, p.ops[P.root]? = some (.root k) := by
  unfold Prog.loadPlaces at hP
  obtain ⟨op, _, hop⟩ := List.mem_filterMap.1 hP
  cases op <;> simp at hop
  exact Prog.placeOf_root hop

/-! ## What is left after a closure is made -/

theorem Prog.mem_fwdIn {p : Prog} {P : Place} {m : Nat × Nat} {b i x : Nat} {blk : Block}
    (hb : p.blocks[b]? = some blk) (hx : blk.instrs[i]? = some x) (ha : p.fwdPt m P.root b i = true)
    {o : Out} (ho : o ∈ p.leftStore Guards.real P x) : o ∈ p.fwdIn Guards.real P m b := by
  unfold Prog.fwdIn
  simp only [hb]
  have hlt : i < blk.instrs.length := (List.getElem?_eq_some_iff.1 hx).1
  have : ∀ (l : List Nat), i ∈ l →
      o ∈ l.foldr (fun i acc =>
        if p.fwdPt m P.root b i then
          match blk.instrs[i]? with
          | some x => Out.union (p.leftStore Guards.real P x) acc
          | none => acc
        else acc) [] := by
    intro l
    induction l with
    | nil => intro h; simp at h
    | cons j l ih =>
      intro h
      simp only [List.foldr_cons]
      rcases List.mem_cons.1 h with rfl | h
      · simp only [ha, ↓reduceIte, hx]
        exact Out.mem_union.2 (Or.inl ho)
      · have := ih h
        split
        · split
          · exact Out.mem_union.2 (Or.inr this)
          · exact this
        · exact this
  exact this _ (List.mem_range.2 hlt)

theorem Prog.mem_leftFwd {p : Prog} {P : Place} {E : List (List Out)} {m : Nat × Nat} {b i x : Nat} {blk : Block}
    (hb : p.blocks[b]? = some blk) (hx : blk.instrs[i]? = some x) (ha : p.fwdPt m P.root b i = true)
    {o : Out} (ho : o ∈ p.leftStore Guards.real P x) : o ∈ p.escSite Guards.real P E m := by
  have hlt : b < p.blocks.length := (List.getElem?_eq_some_iff.1 hb).1
  have hsa : Guards.real.storesAfter = true := rfl
  have hls : Guards.real.loopStops = true := rfl
  unfold Prog.escSite
  simp only [hsa, hls, ↓reduceIte]
  refine Out.mem_union.2 (Or.inr ?_)
  unfold Prog.leftFwd
  exact mem_foldr_union (List.mem_range.2 hlt) (Prog.mem_fwdIn hb hx ha ho)

/-- What an instruction does to a walk adds at most what it may leave. -/
theorem Prog.effG_sub {p : Prog} {P : Place} {x : Nat} {S : List Out} {o : Out}
    (ho : o ∈ (p.effG Guards.real P x).apply S) : o ∈ S ∨ o ∈ p.leftOf Guards.real P x := by
  unfold Prog.effG at ho
  unfold Prog.leftOf
  cases hop : p.ops[x]? with
  | none => simp only [hop, Eff.apply] at ho; exact Or.inl ho
  | some op =>
    simp only [hop] at ho ⊢
    cases op with
    | store a v =>
      cases hpl : p.place a with
      | none => simp only [hpl, Eff.apply] at ho; exact Or.inl ho
      | some S' =>
        simp only [hpl] at ho ⊢
        have hco : Guards.real.coverOf (Place.coverWith Guards.real.ixCover S' P) =
            Place.coverWith Ix.cover S' P := rfl
        rw [hco] at ho
        cases hc : Place.coverWith Ix.cover S' P with
        | none => simp only [hc, Eff.apply] at ho; exact Or.inl ho
        | may =>
          simp only [hc, Eff.apply, Out.mem_union, List.mem_singleton] at ho
          rcases ho with rfl | ho
          · right; simp [Guards.real, hc]
          · exact Or.inl ho
        | must =>
          simp only [hc, Eff.apply, List.mem_singleton] at ho
          subst ho
          right; simp [Guards.real, hc]
    | root k =>
      cases k with
      | false => simp only [Eff.apply] at ho; exact Or.inl ho
      | true =>
        by_cases hr : x = P.root
        · have hst : (Guards.real.allocStops && x == P.root) = true := by simp [Guards.real, hr]
          simp only [hst, ↓reduceIte, Eff.apply, List.mem_singleton] at ho
          subst ho
          right; simp [hr]
        · have hst : (Guards.real.allocStops && x == P.root) = false := by simp [Guards.real, hr]
          simp only [hst, Bool.false_eq_true, ↓reduceIte, Eff.apply] at ho
          exact Or.inl ho
    | _ => simp only [Eff.apply] at ho; exact Or.inl ho

/-! ## What a run owes each closure it made -/

/-- `site` is a place from which the tracer's walk for the closure `e`, when it
escapes, starts: where it is made, in the function; or, for one made in a body,
a call of a body that has where it is made (`Prog.lateTop`). -/
def Prog.escFrom (p : Prog) (e : Nat) (site : Nat × Nat) : Prop :=
  (site ∈ p.makeSites e ∧ p.cloOf site.1 = false) ∨
    ∃ g m, p.bodyEntry g = true ∧ m ∈ p.makeSites e ∧ p.cloOf m.1 = true ∧
      (p.blocksAfter g).contains m.1 = true ∧ site ∈ p.callSites g

/-- What the last store to each cell of the place `P` of the instances `inst`
left is in `outs`, or nothing was written there and the zero value is. -/
def CellsI (p : Prog) (s : St) (inst : List (Nat × Nat)) (P : Place) (outs : List Out) : Prop :=
  ∀ l, P.Denotes s.iv inst l →
    (∃ c, lastWrite s.mem l = some c ∧ Out.val c.src ∈ outs) ∨
    (lastWrite s.mem l = none ∧ p.zeroOf P ∈ outs)

theorem CellsI.of_cells {p : Prog} {s : St} {inst : List (Nat × Nat)} {P : Place} {outs : List Out}
    (h : Cells p s P outs) (hi : instOf inst P.root = instOf s.inst P.root) : CellsI p s inst P outs :=
  fun l hD => h l ⟨hD.1, hi ▸ hD.2.1, hD.2.2⟩

theorem CellsI.to_cells {p : Prog} {s : St} {inst : List (Nat × Nat)} {P : Place} {outs : List Out}
    (h : CellsI p s inst P outs) (hi : instOf inst P.root = instOf s.inst P.root) : Cells p s P outs :=
  fun l hD => h l ⟨hD.1, hi.symm ▸ hD.2.1, hD.2.2⟩

theorem CellsI.congr {p : Prog} {s t : St} {inst : List (Nat × Nat)} {P : Place} {outs : List Out}
    (h : CellsI p s inst P outs) (hm : t.mem = s.mem) (hv : t.iv = s.iv) : CellsI p t inst P outs := by
  intro l hD
  rw [hm]
  rw [hv] at hD
  exact h l hD

theorem CellsI.mono {p : Prog} {s : St} {inst : List (Nat × Nat)} {P : Place} {outs outs' : List Out}
    (h : CellsI p s inst P outs) (hs : ∀ o ∈ outs, o ∈ outs') : CellsI p s inst P outs' := by
  intro l hD
  rcases h l hD with ⟨c, hc, ho⟩ | ⟨hn, ho⟩
  · exact Or.inl ⟨c, hc, hs _ ho⟩
  · exact Or.inr ⟨hn, hs _ ho⟩

/-- What a run at the point `(b, i)` of the function owes the walk for a
closure made at `(bm, im)`, which captured the instances `snap`: what each
cell of them holds is among what reaches `(bm, im)`, or was left after it before
the variable was made again; and while the variable is the one it captured,
the run has not made it again since `(bm, im)`. -/
def EAt (p : Prog) (s : St) (snap : List (Nat × Nat)) (bm im b i : Nat) : Prop :=
  ∀ (P : Place) (E : List (List Out)), P ∈ p.loadPlaces → p.table Guards.real P = some E →
    CellsI p s snap P (p.escSite Guards.real P E (bm, im)) ∧
    (instOf snap P.root = instOf s.inst P.root → p.fwdPt (bm, im) P.root b i = true)

/-- Each instance that a closure captured was made before the next one, with a
nil event. -/
def ESide (p : Prog) (s : St) (snap : List (Nat × Nat)) : Prop :=
  (∀ ro ∈ snap, ro.2 < s.fresh) ∧
  ∀ r o, instOf snap r = some o → p.ops[r]? = some (.root true) → ∃ j : Nat, s.log[j]? = some (r, Val.nil)

theorem ESide.keep {p : Prog} {s t : St} {snap : List (Nat × Nat)} (h : ESide p s snap)
    (hf : s.fresh ≤ t.fresh) (hl : ∃ new, t.log = s.log ++ new) : ESide p t snap := by
  obtain ⟨new, hl⟩ := hl
  refine ⟨fun ro hro => Nat.lt_of_lt_of_le (h.1 ro hro) hf, fun r o h1 h2 => ?_⟩
  obtain ⟨j, hj⟩ := h.2 r o h1 h2
  exact ⟨j, by rw [hl, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hj).1]; exact hj⟩

/-- For each closure that the run made, or that a body it called makes
(`Prog.escMadeIn`). -/
structure EscInv (p : Prog) (s : St) : Prop where
  esc : ∀ c ∈ s.esc, ∃ e bm im, p.ops[c.1]? = some (.mkClosure e) ∧ p.escFrom e (bm, im) ∧
    ESide p s c.2 ∧ EAt p s c.2 bm im s.fpt.1 s.fpt.2

theorem EscInv.init (p : Prog) (iv orc : List Nat) : EscInv p (p.initSt iv orc) :=
  ⟨fun x hx => by simp [Prog.initSt] at hx⟩

theorem EAt.congr {p : Prog} {s t : St} {snap : List (Nat × Nat)} {bm im b i : Nat} (h : EAt p s snap bm im b i)
    (hm : t.mem = s.mem) (hi : t.inst = s.inst) (hv : t.iv = s.iv) : EAt p t snap bm im b i := by
  intro P E hP hE
  obtain ⟨h1, h2⟩ := h P E hP hE
  exact ⟨h1.congr hm hv, fun heq => h2 (hi ▸ heq)⟩

/-- A step that leaves memory, and where the run is in the function, as they are. -/
theorem EscInv.same {p : Prog} {s t : St} (h : EscInv p s) (hm : t.mem = s.mem) (hi : t.inst = s.inst)
    (hv : t.iv = s.iv) (hf : t.fpt = s.fpt) (he : t.esc = s.esc) (hfr : s.fresh ≤ t.fresh)
    (hl : ∃ new, t.log = s.log ++ new) : EscInv p t := by
  refine ⟨fun c hc => ?_⟩
  rw [he] at hc
  obtain ⟨e, bm, im, hop, hpt, hS, hA⟩ := h.esc c hc
  exact ⟨e, bm, im, hop, hpt, hS.keep hfr hl, by rw [hf]; exact hA.congr hm hi hv⟩

/-- An instruction of the function at `(b, i)` that is not a variable made, and
leaves memory as it is. -/
theorem EAt.skip {p : Prog} {s t : St} {snap : List (Nat × Nat)} {bm im b i x : Nat} {blk : Block}
    (h : EAt p s snap bm im b i) (hb : p.blocks[b]? = some blk) (hx : blk.instrs[i]? = some x)
    (hnr : ∀ k, p.ops[x]? ≠ some (.root k)) (hm : t.mem = s.mem) (hi : t.inst = s.inst) (hv : t.iv = s.iv) :
    EAt p t snap bm im b (i + 1) := by
  intro P E hP hE
  obtain ⟨hc, hl⟩ := h P E hP hE
  refine ⟨hc.congr hm hv, fun heq => ?_⟩
  have hne : x ≠ P.root := by
    intro hxr
    obtain ⟨k, hk⟩ := Prog.loadPlaces_root hP
    rw [← hxr] at hk
    exact hnr k hk
  exact Prog.fwdPt_next (hl (hi ▸ heq)) hb hx hne

theorem Prog.leftOf_store {p : Prog} {P : Place} {x a v : Nat} (hop : p.ops[x]? = some (.store a v)) :
    p.leftOf Guards.real P x = p.leftStore Guards.real P x := by
  simp [Prog.leftOf, Prog.leftStore, hop]

/-- A store of the function at `(b, i)`. While the variable is the one the
closure captured, the store is one that `leftFwd` takes. After it is made again,
the store writes another cell than those the closure reads. -/
theorem EAt.store {p : Prog} {s : St} (hwf : p.wf = true) {snap : List (Nat × Nat)} {bm im b i x a v : Nat}
    {blk : Block} (h : EAt p s snap bm im b i) (hb : p.blocks[b]? = some blk) (hx : blk.instrs[i]? = some x)
    (hop : p.ops[x]? = some (.store a v)) {l : Loc} {orc' : List Nat} {w : Val}
    (hev : p.evalAddr s.iv s.inst p.ops.length a s.orc = some (l, orc')) :
    EAt p { s with mem := ⟨l, w, v⟩ :: s.mem, orc := orc', idx := s.idx + 1 } snap bm im b (i + 1) := by
  intro P E hP hE
  obtain ⟨hc, hl⟩ := h P E hP hE
  have hne : x ≠ P.root := by
    intro hxr
    obtain ⟨k, hk⟩ := Prog.loadPlaces_root hP
    rw [← hxr, hop] at hk
    cases hk
  refine ⟨?_, fun heq => Prog.fwdPt_next (hl heq) hb hx hne⟩
  by_cases hlive : instOf snap P.root = instOf s.inst P.root
  · have hC := Cells.store hwf hop hev hP (hc.to_cells hlive) (w := w)
    refine CellsI.of_cells (hC.mono fun o ho => ?_) hlive
    rcases Prog.effG_sub ho with ho | ho
    · exact ho
    · rw [Prog.leftOf_store hop] at ho
      exact Prog.mem_leftFwd hb hx (hl hlive) ho
  · intro l' hD'
    obtain ⟨S, hS, hSD⟩ := Prog.evalAddr_denotes p s.iv s.inst _ a s.orc l orc' hev
    have hll : l' ≠ l := by
      intro hl'
      subst hl'
      apply hlive
      have h1 : l'.root = P.root := hD'.1
      have h2 : l'.root = S.root := hSD.1
      rw [hD'.2.1, ← h1, h2, hSD.2.1]
    have hlw : lastWrite (⟨l, w, v⟩ :: s.mem) l' = lastWrite s.mem l' := by
      simp [lastWrite, Ne.symm hll]
    show _ ∨ _
    simp only [hlw]
    exact hc l' hD'

/-- A variable made at `(b, i)`. Made again, it is another than the one a closure
captured, whose cells keep what they hold. -/
theorem EAt.root {p : Prog} {s : St} {snap : List (Nat × Nat)} {bm im b i x : Nat} {blk : Block}
    (hS : ESide p s snap) (h : EAt p s snap bm im b i) (hb : p.blocks[b]? = some blk)
    (hx : blk.instrs[i]? = some x) :
    EAt p { s with log := s.log ++ [(x, .nil)], inst := (x, s.fresh) :: s.inst, fresh := s.fresh + 1, idx := s.idx + 1 }
      snap bm im b (i + 1) := by
  intro P E hP hE
  obtain ⟨hc, hl⟩ := h P E hP hE
  refine ⟨hc.congr rfl rfl, fun heq => ?_⟩
  by_cases hr : P.root = x
  · exfalso
    have h1 : instOf snap P.root = some s.fresh := by
      have := heq
      simp only at this
      rw [this, hr]
      exact instOf_cons_self
    obtain ⟨ro, hro, hv⟩ := instOf_mem h1
    have := hS.1 ro hro
    omega
  · have heq' : instOf snap P.root = instOf s.inst P.root := by
      rw [heq]
      exact instOf_cons_ne hr
    exact Prog.fwdPt_next (hl heq') hb hx (Ne.symm hr)

/-- An instruction, which moves the point of the function on by one when the run
is in the function. -/
theorem EscInv.instr {p : Prog} {s t : St} (h : EscInv p s) (he : t.esc = s.esc) (hfr : s.fresh ≤ t.fresh) (hl : ∃ new, t.log = s.log ++ new)
    (hmain : s.ret = none → t.fpt = (s.blk, s.idx + 1))
    (hbody : ∀ f, s.ret = some f → t.fpt = s.fpt ∧ t.mem = s.mem ∧ t.inst = s.inst ∧ t.iv = s.iv)
    (hstep : s.ret = none → ∀ snap bm im, ESide p s snap → EAt p s snap bm im s.blk s.idx →
      EAt p t snap bm im s.blk (s.idx + 1)) :
    EscInv p t := by
  cases hret : s.ret with
  | some f =>
    obtain ⟨hf, hm, hin, hv⟩ := hbody f hret
    exact h.same hm hin hv hf he hfr hl
  | none =>
    refine ⟨fun c hc => ?_⟩
    rw [he] at hc
    obtain ⟨e, bm, im, hop, hpt, hS, hA⟩ := h.esc c hc
    have hfs : s.fpt = (s.blk, s.idx) := by simp [St.fpt, hret]
    rw [hfs] at hA
    rw [hmain hret]
    exact ⟨e, bm, im, hop, hpt, hS.keep hfr hl, hstep hret c.2 bm im hS hA⟩

theorem Prog.wf_mk {p : Prog} (h : p.wf = true) {x e : Nat} (hop : p.ops[x]? = some (.mkClosure e)) :
    ∃ blk, p.blocks[e]? = some blk ∧ blk.clo = true ∧ blk.preds = [] := by
  have h := Prog.wf_clo h
  unfold Prog.wfClo at h
  simp only [Bool.and_eq_true] at h
  have h1 := (List.all_eq_true.1 h.1.1.1.1) _ (List.mem_of_getElem? hop)
  simp only at h1
  cases hbe : p.blocks[e]? with
  | none => simp [hbe] at h1
  | some blk =>
    simp only [hbe, Option.any_some, Bool.and_eq_true] at h1
    exact ⟨blk, rfl, h1.1, by simpa using h1.2⟩

theorem Prog.mem_makeSites {p : Prog} {x e b i : Nat} (hop : p.ops[x]? = some (.mkClosure e))
    (hpt : p.pointOf x = some (b, i)) : (b, i) ∈ p.makeSites e := by
  unfold Prog.makeSites
  refine List.mem_filterMap.2 ⟨x, List.mem_range.2 (List.getElem?_eq_some_iff.1 hop).1, ?_⟩
  simp [hop, hpt]

/-- The closure of each place it is made at is a block of the program. -/
theorem Prog.lt_of_mem_makeSites {p : Prog} (h : p.wf = true) {e : Nat} {m : Nat × Nat}
    (hm : m ∈ p.makeSites e) : e < p.blocks.length := by
  unfold Prog.makeSites at hm
  obtain ⟨y, -, hy⟩ := List.mem_filterMap.1 hm
  cases hopy : p.ops[y]? with
  | none => simp [hopy] at hy
  | some op =>
    cases op with
    | mkClosure e' =>
      simp only [hopy] at hy
      split at hy
      · rename_i he'
        subst e'
        obtain ⟨blk, hbe, -, -⟩ := Prog.wf_mk h hopy
        exact (List.getElem?_eq_some_iff.1 hbe).1
      · simp at hy
    | _ => simp [hopy] at hy

theorem Prog.lt_of_bodyEntry {p : Prog} {g : Nat} (h : p.bodyEntry g = true) : g < p.blocks.length := by
  unfold Prog.bodyEntry at h
  cases hg : p.blocks[g]? with
  | none => simp [hg] at h
  | some blk => exact (List.getElem?_eq_some_iff.1 hg).1

/-- The blocks that a run reaches from where the walk for a closure that escapes
starts, before a variable is made again, are closed under the blocks they lead
to. -/
theorem Prog.wf_fwdClosed {p : Prog} (h : p.wf = true) {e : Nat} {m : Nat × Nat} (hf : p.escFrom e m)
    {P : Place} (hP : P ∈ p.loadPlaces) : p.fwdClosed m P.root = true := by
  obtain ⟨k, hk⟩ := Prog.loadPlaces_root hP
  have hr : P.root < p.ops.length := (List.getElem?_eq_some_iff.1 hk).1
  have h' := Prog.wf_esc h
  unfold Prog.wfEsc at h'
  have hsite : ∃ g < p.blocks.length, m ∈ p.makeSites g ++ p.lateSites g := by
    rcases hf with ⟨hm, -⟩ | ⟨g, m', hg, hm', hclo, hin, hcs⟩
    · exact ⟨e, Prog.lt_of_mem_makeSites h hm, List.mem_append_left _ hm⟩
    · refine ⟨g, Prog.lt_of_bodyEntry hg, List.mem_append_right _ ?_⟩
      have hany : (List.range p.blocks.length).any (fun e =>
          (p.makeSites e).any fun m => p.cloOf m.1 && (p.blocksAfter g).contains m.1) = true :=
        List.any_eq_true.2 ⟨e, List.mem_range.2 (Prog.lt_of_mem_makeSites h hm'),
          List.any_eq_true.2 ⟨m', hm', by rw [hclo, hin]; rfl⟩⟩
      simp only [Prog.lateSites, hg, hany, Bool.and_self, ite_true]
      exact hcs
  obtain ⟨g, hlt, hin⟩ := hsite
  have h1 := (List.all_eq_true.1 ((List.all_eq_true.1 h') g (List.mem_range.2 hlt))) m hin
  simp only [Bool.and_eq_true] at h1
  exact (List.all_eq_true.1 h1.2) _ (List.mem_range.2 hr)

/-- A step from the end of a block of the function to a block it leads to. -/
theorem EscInv.block {p : Prog} {s t : St} (hwf : p.wf = true) (h : EscInv p s) {b : Block} {k : Nat}
    (hb : p.blocks[s.blk]? = some b) (hlen : b.instrs.length ≤ s.idx) (hk : k ∈ b.succs) (hm : t.mem = s.mem)
    (hin : t.inst = s.inst) (hv : t.iv = s.iv) (he : t.esc = s.esc) (hfr : s.fresh ≤ t.fresh)
    (hl : ∃ new, t.log = s.log ++ new) (hret : s.ret = none) (hf : t.fpt = (k, 0)) : EscInv p t := by
  refine ⟨fun c hc => ?_⟩
  rw [he] at hc
  obtain ⟨e, bm, im, hop, hpt, hS, hA⟩ := h.esc c hc
  have hfs : s.fpt = (s.blk, s.idx) := by simp [St.fpt, hret]
  rw [hfs] at hA
  rw [hf]
  refine ⟨e, bm, im, hop, hpt, hS.keep hfr hl, fun P E hP hE => ?_⟩
  obtain ⟨h1, h2⟩ := hA P E hP hE
  exact ⟨h1.congr hm hv, fun heq => Prog.fwdPt_succ (Prog.wf_fwdClosed hwf hpt hP) (h2 (hin ▸ heq)) hb hlen hk⟩

/-- A `mkClosure`: it captures the instances made last, and what reaches it is
what the walk of the function finds there. -/
theorem EscInv.made {p : Prog} {s : St} (hR : RunInv p s) (h : EscInv p s)
    {b : Block} {x e : Nat} (hb : p.blocks[s.blk]? = some b) (hi : b.instrs[s.idx]? = some x)
    (hop : p.ops[x]? = some (.mkClosure e)) (hpt : p.pointOf x = some (s.blk, s.idx)) (hret : s.ret = none) :
    EscInv p { s with idx := s.idx + 1, esc := (x, s.inst) :: s.esc } := by
  have hnc : p.cloOf s.blk = false := hR.clo.1 hret
  have hbc : b.clo = false := by simpa [Prog.cloOf, hb] using hnc
  have hfs : s.fpt = (s.blk, s.idx) := by simp [St.fpt, hret]
  have hft : ({ s with idx := s.idx + 1, esc := (x, s.inst) :: s.esc } : St).fpt = (s.blk, s.idx + 1) := by
    simp [St.fpt, hret]
  have hnr : ∀ k, p.ops[x]? ≠ some (.root k) := fun k hh => by rw [hop] at hh; cases hh
  refine ⟨fun c hc => ?_⟩
  rw [hft]
  rcases List.mem_cons.1 hc with rfl | hc
  · refine ⟨e, s.blk, s.idx, hop, Or.inl ⟨Prog.mem_makeSites hop hpt, hnc⟩,
      ⟨fun ro hro => hR.log.instFresh ro hro, fun r o h1 h2 => hR.log.roots r o h1 h2⟩,
      fun P E hP hE => ⟨?_, fun _ => Prog.fwdPt_made⟩⟩
    refine CellsI.of_cells (((hR.mem.cell.cells (hR.einst hret) hP hE).congr rfl rfl rfl).mono fun o ho => ?_) rfl
    unfold Prog.escSite
    refine Out.mem_union.2 (Or.inl ?_)
    simpa [Prog.siteOut, Prog.outAt, hb, Prog.topOf_main hb hbc] using ho
  · obtain ⟨e', bm, im, hop', hpt', hS, hA⟩ := h.esc c hc
    rw [hfs] at hA
    exact ⟨e', bm, im, hop', hpt', hS, hA.skip hb hi hnr rfl rfl rfl⟩

/-- A call of a closure from the function. Each closure that escapes that its
body makes counts as made here (`Prog.escMadeIn`), with the instances made last:
the walk for it starts at the call (`Prog.lateTop`), and what reaches the call
is what the walk of the function finds there. -/
theorem EscInv.call {p : Prog} {s : St} (hwf : p.wf = true) (hR : RunInv p s) (h : EscInv p s)
    {b : Block} {x e : Nat} (hb : p.blocks[s.blk]? = some b) (hi : b.instrs[s.idx]? = some x)
    (hop : p.ops[x]? = some (.callFn e)) (hpt : p.pointOf x = some (s.blk, s.idx)) (hret : s.ret = none) :
    EscInv p { s with blk := e, idx := 0, prev := s.blk, ret := some ⟨s.blk, s.idx + 1, s.prev⟩,
                      esc := (p.escMadeIn e).map (fun y => (y, s.inst)) ++ s.esc } := by
  obtain ⟨be, hbe, hcl, hpr⟩ := Prog.wf_call hwf hop
  have hnc : p.cloOf s.blk = false := hR.clo.1 hret
  have hbc : b.clo = false := by simpa [Prog.cloOf, hb] using hnc
  have hfs : s.fpt = (s.blk, s.idx) := by simp [St.fpt, hret]
  have hnr : ∀ k, p.ops[x]? ≠ some (.root k) := fun k hh => by rw [hop] at hh; cases hh
  have hg : p.bodyEntry e = true := by simp [Prog.bodyEntry, hbe, hcl, hpr]
  have hcs : (s.blk, s.idx) ∈ p.callSites e := by
    unfold Prog.callSites
    refine List.mem_filterMap.2 ⟨x, List.mem_range.2 (List.getElem?_eq_some_iff.1 hop).1, ?_⟩
    simp [hop, hpt]
  have hft : ({ s with blk := e, idx := 0, prev := s.blk, ret := some ⟨s.blk, s.idx + 1, s.prev⟩,
                       esc := (p.escMadeIn e).map (fun y => (y, s.inst)) ++ s.esc } : St).fpt =
      (s.blk, s.idx + 1) := by
    simp [St.fpt]
  refine ⟨fun c hc => ?_⟩
  rw [hft]
  rcases List.mem_append.1 hc with hc | hc
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hc
    unfold Prog.escMadeIn at hy
    obtain ⟨-, hy⟩ := List.mem_filter.1 hy
    cases hopy : p.ops[y]? with
    | none => simp [hopy] at hy
    | some op =>
      cases op with
      | mkClosure ei =>
        simp only [hopy, Bool.and_eq_true] at hy
        obtain ⟨-, hy⟩ := hy
        cases hptm : p.pointOf y with
        | none => simp [hptm] at hy
        | some m =>
          simp only [hptm, Option.any_some, Bool.and_eq_true] at hy
          refine ⟨ei, s.blk, s.idx, rfl, Or.inr ⟨e, m, hg, Prog.mem_makeSites hopy hptm, hy.1, hy.2, hcs⟩,
            ⟨fun ro hro => hR.log.instFresh ro hro, fun r o h1 h2 => hR.log.roots r o h1 h2⟩,
            fun P E hP hE => ⟨?_, fun _ => Prog.fwdPt_made⟩⟩
          refine CellsI.of_cells (((hR.mem.cell.cells (hR.einst hret) hP hE).congr rfl rfl rfl).mono
            fun o ho => ?_) rfl
          unfold Prog.escSite
          refine Out.mem_union.2 (Or.inl ?_)
          simpa [Prog.siteOut, Prog.outAt, hb, Prog.topOf_main hb hbc] using ho
      | _ => simp [hopy] at hy
  · obtain ⟨e', bm, im, hop', hpt', hS, hA⟩ := h.esc c hc
    rw [hfs] at hA
    exact ⟨e', bm, im, hop', hpt', hS, hA.skip hb hi hnr rfl rfl rfl⟩

/-! ## The body of a closure that escapes runs at any point -/

/-- What a list of walks finds, one for each of `l`, added to `acc`, has what
`acc` has. -/
theorem mem_foldr_union_acc {α : Type} {l : List α} {f : α → List Out} {acc : List Out} {o : Out}
    (ho : o ∈ acc) : o ∈ l.foldr (fun r acc => Out.union (f r) acc) acc := by
  induction l with
  | nil => exact ho
  | cons q l ih => exact Out.mem_union.2 (Or.inr ih)

/-- What a list of walks finds, one for each of `l`, added to `acc`, has what
the walk for each finds. -/
theorem mem_foldr_union' {α : Type} {r : α} {l : List α} {f : α → List Out} {acc : List Out} {o : Out}
    (hr : r ∈ l) (ho : o ∈ f r) : o ∈ l.foldr (fun r acc => Out.union (f r) acc) acc := by
  induction l with
  | nil => simp at hr
  | cons q l ih =>
    simp only [List.foldr_cons, Out.mem_union]
    rcases List.mem_cons.1 hr with rfl | hr
    · exact Or.inl ho
    · exact Or.inr (ih hr)

/-- What the walk for a closure that escapes finds from a call of a body has
what the walk for a nested closure that escapes finds at a block of that body. -/
theorem Prog.mem_lateTop {p : Prog} {P : Place} {E : List (List Out)} {g b : Nat} {cs : Nat × Nat}
    (hg : p.bodyEntry g = true) (hb : (p.blocksAfter g).contains b = true) (hcs : cs ∈ p.callSites g)
    {o : Out} (ho : o ∈ p.escSite Guards.real P E cs) : o ∈ p.lateTop Guards.real P E b := by
  have hlr : Guards.real.lateRuns = true := rfl
  unfold Prog.lateTop
  have : ∀ (l : List Nat), g ∈ l →
      o ∈ l.foldr (fun g acc =>
        if p.bodyEntry g && (p.blocksAfter g).contains b then
          (p.callSites g).foldr (fun cs acc =>
            Out.union (if Guards.real.lateRuns then p.escSite Guards.real P E cs
              else p.siteOut Guards.real P E cs) acc) acc
        else acc) [] := by
    intro l
    induction l with
    | nil => intro h; simp at h
    | cons q l ih =>
      intro h
      simp only [List.foldr_cons]
      rcases List.mem_cons.1 h with rfl | h
      · simp only [hg, hb, Bool.and_self, ↓reduceIte, hlr]
        exact mem_foldr_union' hcs ho
      · have := ih h
        split
        · exact mem_foldr_union_acc this
        · exact this
  exact this _ (List.mem_range.2 (Prog.lt_of_bodyEntry hg))

theorem Prog.mem_escOut {p : Prog} {P : Place} {E : List (List Out)} {e bm im : Nat}
    (hf : p.escFrom e (bm, im)) (hesc : p.escaping e = true)
    {o : Out} (ho : o ∈ p.escSite Guards.real P E (bm, im)) : o ∈ p.escOut Guards.real P E e := by
  have hnr : Guards.real.nestedRuns = true := rfl
  unfold Prog.escOut
  simp only [hesc, ↓reduceIte]
  rcases hf with ⟨hsite, hnc⟩ | ⟨g, m, hg, hm, hmc, hgm, hcs⟩
  · refine mem_foldr_union hsite ?_
    simp only [Prog.escSiteAt, hnr, hnc, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact ho
  · refine mem_foldr_union hm ?_
    simp only [Prog.escSiteAt, hnr, hmc, Bool.and_self, ↓reduceIte]
    exact Prog.mem_lateTop hg hgm hcs ho

/-- The body of a closure that escaped runs from a point of the function, and
reads the instances it captured. What the walk finds where it was made, and what
was left after before the variable was made again, is among what the walk finds
at the entry of the body (`Prog.escOut`). The body comes back to the same point,
with memory as it is now. -/
theorem RunInv.escRun {p : Prog} {s : St} (hwf : p.wf = true) (h : RunInv p s) (hd : DeferInv p s)
    (he : EscInv p s) {t : St} (ht : t ∈ p.escRuns s) : RunInv p t ∧ DeferInv p t ∧ EscInv p t := by
  unfold Prog.escRuns at ht
  split at ht
  · rename_i hret
    obtain ⟨c, hc, ht⟩ := List.mem_filterMap.1 ht
    split at ht
    · rename_i e hop
      split at ht
      · rename_i hesc
        simp only [Option.some.injEq] at ht
        subst ht
        obtain ⟨be, hbe, hcl, hpr⟩ := Prog.wf_mk hwf hop
        have hnc : p.cloOf s.blk = false := h.clo.1 hret
        have hfs : s.fpt = (s.blk, s.idx) := by simp [St.fpt, hret]
        obtain ⟨e', bm, im, hop', hpt, hS, hA⟩ := he.esc c hc
        rw [hop] at hop'
        cases hop'
        rw [hfs] at hA
        refine ⟨⟨h.prov, ⟨?_⟩, h.log.of_ext rfl rfl rfl (new := []) (by simp), ?_, ?_,
          ⟨fun hh => by simp at hh, fun c' hc' => ?_⟩⟩, ?_, ?_⟩
        · intro P E l hP hE hD
          have hin : ∀ o, o ∈ p.escSite Guards.real P E (bm, im) → o ∈ p.outAt Guards.real P E e 0 := by
            intro o ho
            have h1 := Prog.mem_escOut hpt hesc ho
            have hck : Guards.real.capturedKnown = true := rfl
            simp only [Prog.outAt, hbe, Prog.walkFrom, Prog.topOf, Prog.topOfW, hcl, hpr, List.isEmpty_nil, Bool.and_self,
              ↓reduceIte, hck]
            exact Out.mem_union.2 (Or.inr (Out.mem_union.2 (Or.inr h1)))
          exact (((hA P E hP hE).1.congr rfl rfl).mono hin) l hD
        · simp [Prog.cloOf, hbe, hcl]
        · intro f hf
          simp only [Option.some.injEq] at hf
          subst hf
          exact ⟨hnc, h.mem.cell.congr rfl (by simp [St.einst, h.cap.fn hret]) rfl⟩
        · simp only [Option.some.injEq] at hc'
          subst hc'
          exact hS.2
        · exact hd.same rfl rfl rfl (by simp [St.fpt, hret]) rfl
        · exact he.same rfl rfl rfl (by simp [St.fpt, hret]) rfl (Nat.le_refl _) ⟨[], by simp⟩
      · simp at ht
    · simp at ht
  · simp at ht

end ZerologLintCtx
