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

/-! ## The points after a closure is made -/

theorem Prog.afterPt_next {p : Prog} {m : Nat × Nat} {b i : Nat} (h : p.afterPt m b i = true) :
    p.afterPt m b (i + 1) = true := by
  unfold Prog.afterPt at *
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at *
  rcases h with ⟨h1, h2⟩ | h
  · exact Or.inl ⟨h1, by omega⟩
  · exact Or.inr h

theorem Prog.afterPt_succ {p : Prog} {m : Nat × Nat} {b i t : Nat} {blk : Block}
    (hc : p.followClosed m.1 = true) (h : p.afterPt m b i = true) (hb : p.blocks[b]? = some blk)
    (ht : t ∈ blk.succs) : p.afterPt m t 0 = true := by
  unfold Prog.followClosed at hc
  simp only [Bool.and_eq_true] at hc
  unfold Prog.afterPt at *
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at *
  right
  rcases h with ⟨rfl, -⟩ | h
  · have := (List.all_eq_true.1 hc.1) t (by simpa [hb] using ht)
    simpa using this
  · have h1 := (List.all_eq_true.1 hc.2) b (by simpa using h)
    simp only [hb, Option.map_some, Option.getD_some] at h1
    simpa using (List.all_eq_true.1 h1) t ht

/-! ## What is left after a closure is made -/

theorem Prog.mem_leftIn {p : Prog} {P : Place} {m : Nat × Nat} {b i x : Nat} {blk : Block}
    (hb : p.blocks[b]? = some blk) (hx : blk.instrs[i]? = some x) (ha : p.afterPt m b i = true)
    {o : Out} (ho : o ∈ p.leftOf Guards.real P x) : o ∈ p.leftIn Guards.real P m b := by
  unfold Prog.leftIn
  simp only [hb]
  have hlt : i < blk.instrs.length := (List.getElem?_eq_some_iff.1 hx).1
  have : ∀ (l : List Nat), i ∈ l →
      o ∈ l.foldr (fun i acc =>
        if p.afterPt m b i then
          match blk.instrs[i]? with
          | some x => Out.union (p.leftOf Guards.real P x) acc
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

theorem Prog.mem_leftAfter {p : Prog} {P : Place} {m : Nat × Nat} {b i x : Nat} {blk : Block}
    (hb : p.blocks[b]? = some blk) (hx : blk.instrs[i]? = some x) (ha : p.afterPt m b i = true)
    {o : Out} (ho : o ∈ p.leftOf Guards.real P x) : o ∈ p.leftAfter Guards.real P m := by
  have hlt : b < p.blocks.length := (List.getElem?_eq_some_iff.1 hb).1
  unfold Prog.leftAfter
  exact mem_foldr_union (List.mem_range.2 hlt) (Prog.mem_leftIn hb hx ha ho)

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

theorem Prog.leftAfter_sub_escSite {p : Prog} {P : Place} {E : List (List Out)} {m : Nat × Nat} {o : Out}
    (ho : o ∈ p.leftAfter Guards.real P m) : o ∈ p.escSite Guards.real P E m := by
  have hsa : Guards.real.storesAfter = true := rfl
  unfold Prog.escSite
  simp only [hsa, ↓reduceIte]
  exact Out.mem_union.2 (Or.inr ho)

/-! ## What a run owes each closure it made -/

/-- What a run at the point `(b, i)` of the function owes the walk for a
closure made at `(bm, im)`: the point is after it, and what each cell holds is
among what reaches `(bm, im)` or was left after it. -/
def EAt (p : Prog) (s : St) (bm im b i : Nat) : Prop :=
  p.afterPt (bm, im) b i = true ∧
  ∀ (P : Place) (E : List (List Out)), P ∈ p.loadPlaces → p.table Guards.real P = some E →
    Cells p s P (p.escSite Guards.real P E (bm, im))

/-- For each closure that the run made. -/
structure EscInv (p : Prog) (s : St) : Prop where
  esc : ∀ x ∈ s.esc, ∃ e bm im, p.ops[x]? = some (.mkClosure e) ∧ p.pointOf x = some (bm, im) ∧
    EAt p s bm im s.fpt.1 s.fpt.2

theorem EscInv.init (p : Prog) (iv orc : List Nat) : EscInv p (p.initSt iv orc) :=
  ⟨fun x hx => by simp [Prog.initSt] at hx⟩

theorem EAt.congr {p : Prog} {s t : St} {bm im b i : Nat} (h : EAt p s bm im b i) (hm : t.mem = s.mem)
    (hi : t.inst = s.inst) (hv : t.iv = s.iv) : EAt p t bm im b i :=
  ⟨h.1, fun P E hP hE => (h.2 P E hP hE).congr hm hi hv⟩

/-- A step that leaves memory, and where the run is in the function, as they are. -/
theorem EscInv.same {p : Prog} {s t : St} (h : EscInv p s) (hm : t.mem = s.mem) (hi : t.inst = s.inst)
    (hv : t.iv = s.iv) (hf : t.fpt = s.fpt) (he : t.esc = s.esc) : EscInv p t := by
  refine ⟨fun x hx => ?_⟩
  rw [he] at hx
  obtain ⟨e, bm, im, hop, hpt, hA⟩ := h.esc x hx
  exact ⟨e, bm, im, hop, hpt, by rw [hf]; exact hA.congr hm hi hv⟩

/-- An instruction of the function at `(b, i)`, after the closure. -/
theorem EAt.advance {p : Prog} {s t : St} {bm im b i x : Nat} {blk : Block} (h : EAt p s bm im b i)
    (hb : p.blocks[b]? = some blk) (hx : blk.instrs[i]? = some x)
    (htr : ∀ P outs, P ∈ p.loadPlaces → Cells p s P outs → Cells p t P ((p.effG Guards.real P x).apply outs)) :
    EAt p t bm im b (i + 1) := by
  refine ⟨Prog.afterPt_next h.1, fun P E hP hE => ?_⟩
  refine (htr P _ hP (h.2 P E hP hE)).mono fun o ho => ?_
  rcases Prog.effG_sub ho with ho | ho
  · exact ho
  · exact Prog.leftAfter_sub_escSite (Prog.mem_leftAfter hb hx h.1 ho)

/-- An instruction that is not a `mkClosure`. -/
theorem EscInv.instr {p : Prog} {s t : St} (h : EscInv p s)
    {b : Block} {x : Nat} (hb : p.blocks[s.blk]? = some b) (hi : b.instrs[s.idx]? = some x)
    (he : t.esc = s.esc)
    (hmain : s.ret = none → t.fpt = (s.blk, s.idx + 1))
    (hbody : ∀ f, s.ret = some f → t.fpt = s.fpt ∧ t.mem = s.mem ∧ t.inst = s.inst ∧ t.iv = s.iv)
    (htr : ∀ P outs, P ∈ p.loadPlaces → Cells p s P outs → Cells p t P ((p.effG Guards.real P x).apply outs)) :
    EscInv p t := by
  cases hret : s.ret with
  | some f =>
    obtain ⟨hf, hm, hin, hv⟩ := hbody f hret
    exact h.same hm hin hv hf he
  | none =>
    refine ⟨fun y hy => ?_⟩
    rw [he] at hy
    obtain ⟨e, bm, im, hop, hpt, hA⟩ := h.esc y hy
    have hfs : s.fpt = (s.blk, s.idx) := by simp [St.fpt, hret]
    rw [hfs] at hA
    rw [hmain hret]
    exact ⟨e, bm, im, hop, hpt, hA.advance hb hi htr⟩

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

/-- The blocks that follow where a closure is made are closed under the blocks
they lead to. -/
theorem Prog.wf_followClosed {p : Prog} (h : p.wf = true) {x e : Nat} (hop : p.ops[x]? = some (.mkClosure e))
    {b i : Nat} (hpt : p.pointOf x = some (b, i)) : p.followClosed b = true := by
  obtain ⟨blk, hbe, -, -⟩ := Prog.wf_mk h hop
  have hlt : e < p.blocks.length := (List.getElem?_eq_some_iff.1 hbe).1
  have h := Prog.wf_esc h
  unfold Prog.wfEsc at h
  exact (List.all_eq_true.1 ((List.all_eq_true.1 h) e (List.mem_range.2 hlt))) _ (Prog.mem_makeSites hop hpt)

/-- A step from the end of a block of the function to a block it leads to. -/
theorem EscInv.block {p : Prog} {s t : St} (hwf : p.wf = true) (h : EscInv p s) {b : Block} {k : Nat}
    (hb : p.blocks[s.blk]? = some b) (hk : k ∈ b.succs) (hm : t.mem = s.mem) (hin : t.inst = s.inst)
    (hv : t.iv = s.iv) (he : t.esc = s.esc) (hret : s.ret = none) (hf : t.fpt = (k, 0)) : EscInv p t := by
  refine ⟨fun y hy => ?_⟩
  rw [he] at hy
  obtain ⟨e, bm, im, hop, hpt, hA⟩ := h.esc y hy
  have hfs : s.fpt = (s.blk, s.idx) := by simp [St.fpt, hret]
  rw [hfs] at hA
  rw [hf]
  exact ⟨e, bm, im, hop, hpt, Prog.afterPt_succ (Prog.wf_followClosed hwf hop hpt) hA.1 hb hk,
    (hA.congr hm hin hv).2⟩

/-- A `mkClosure`: what reaches it is what the walk of the function finds there. -/
theorem EscInv.made {p : Prog} {s : St} (hR : RunInv p s) (h : EscInv p s)
    {b : Block} {x e : Nat} (hb : p.blocks[s.blk]? = some b) (hi : b.instrs[s.idx]? = some x)
    (hop : p.ops[x]? = some (.mkClosure e)) (hpt : p.pointOf x = some (s.blk, s.idx)) (hret : s.ret = none) :
    EscInv p { s with idx := s.idx + 1, esc := x :: s.esc } := by
  have hnc : p.cloOf s.blk = false := hR.clo.1 hret
  have hbc : b.clo = false := by simpa [Prog.cloOf, hb] using hnc
  have hskip : ∀ P, p.effG Guards.real P x = .skip := fun P =>
    Prog.effG_skip (fun a v hh => by rw [hop] at hh; cases hh) (fun hh => by rw [hop] at hh; cases hh)
  have hfs : s.fpt = (s.blk, s.idx) := by simp [St.fpt, hret]
  have hft : ({ s with idx := s.idx + 1, esc := x :: s.esc } : St).fpt = (s.blk, s.idx + 1) := by
    simp [St.fpt, hret]
  have htr : ∀ P outs, P ∈ p.loadPlaces → Cells p s P outs →
      Cells p { s with idx := s.idx + 1, esc := x :: s.esc } P ((p.effG Guards.real P x).apply outs) := by
    intro P outs _ hc
    rw [hskip P]
    exact hc.congr rfl rfl rfl
  refine ⟨fun y hy => ?_⟩
  rw [hft]
  rcases List.mem_cons.1 hy with rfl | hy
  · refine ⟨e, s.blk, s.idx, hop, hpt, ?_, fun P E hP hE => ?_⟩
    · simp [Prog.afterPt]
    · refine ((hR.mem.cell.cells hP hE).congr rfl rfl rfl).mono fun o ho => ?_
      unfold Prog.escSite
      refine Out.mem_union.2 (Or.inl ?_)
      simpa [Prog.siteOut, Prog.outAt, hb, Prog.topOf_main hb hbc] using ho
  · obtain ⟨e', bm, im, hop', hpt', hA⟩ := h.esc y hy
    rw [hfs] at hA
    exact ⟨e', bm, im, hop', hpt', hA.advance hb hi htr⟩

/-! ## The body of a closure that escapes runs at any point -/

theorem Prog.mem_escOut {p : Prog} {P : Place} {E : List (List Out)} {x e bm im : Nat}
    (hop : p.ops[x]? = some (.mkClosure e)) (hpt : p.pointOf x = some (bm, im)) (hesc : p.escaping e = true)
    {o : Out} (ho : o ∈ p.escSite Guards.real P E (bm, im)) : o ∈ p.escOut Guards.real P E e := by
  have hsite := Prog.mem_makeSites hop hpt
  unfold Prog.escOut
  simp only [hesc, ↓reduceIte]
  have : ∀ (l : List (Nat × Nat)), (bm, im) ∈ l →
      o ∈ l.foldr (fun m acc => Out.union (p.escSite Guards.real P E m) acc) [] := by
    intro l
    induction l with
    | nil => intro h; simp at h
    | cons q l ih =>
      intro h
      simp only [List.foldr_cons, Out.mem_union]
      rcases List.mem_cons.1 h with rfl | h
      · exact Or.inl ho
      · exact Or.inr (ih h)
  exact this _ hsite

/-- The body of a closure that escaped runs from a point of the function. What
the walk finds where it was made, and what was left after, is among what the
walk finds at the entry of the body (`Prog.escOut`). The body comes back to
the same point, with memory as it is now. -/
theorem RunInv.escRun {p : Prog} {s : St} (hwf : p.wf = true) (h : RunInv p s) (hd : DeferInv p s)
    (he : EscInv p s) {t : St} (ht : t ∈ p.escRuns s) : RunInv p t ∧ DeferInv p t ∧ EscInv p t := by
  unfold Prog.escRuns at ht
  split at ht
  · rename_i hret
    obtain ⟨x, hx, ht⟩ := List.mem_filterMap.1 ht
    split at ht
    · rename_i e hop
      split at ht
      · rename_i hesc
        simp only [Option.some.injEq] at ht
        subst ht
        obtain ⟨be, hbe, hcl, hpr⟩ := Prog.wf_mk hwf hop
        have hnc : p.cloOf s.blk = false := h.clo.1 hret
        have hfs : s.fpt = (s.blk, s.idx) := by simp [St.fpt, hret]
        obtain ⟨e', bm, im, hop', hpt, hA⟩ := he.esc x hx
        rw [hop] at hop'
        cases hop'
        refine ⟨⟨h.prov, ⟨?_⟩, h.log.of_ext rfl rfl rfl (new := []) (by simp), ?_, ?_⟩, ?_, ?_⟩
        · intro P E l hP hE hD
          have hin : ∀ o, o ∈ p.escSite Guards.real P E (bm, im) → o ∈ p.outAt Guards.real P E e 0 := by
            intro o ho
            have h1 := Prog.mem_escOut hop hpt hesc ho
            have hck : Guards.real.capturedKnown = true := rfl
            simp only [Prog.outAt, hbe, Prog.walkFrom, Prog.topOf, hcl, hpr, List.isEmpty_nil, Bool.and_self,
              ↓reduceIte, hck]
            exact Out.mem_union.2 (Or.inr (Out.mem_union.2 (Or.inr h1)))
          exact ((hA.2 P E hP hE).mono hin) l hD
        · simp [Prog.cloOf, hbe, hcl]
        · intro f hf
          simp only [Option.some.injEq] at hf
          subst hf
          exact ⟨hnc, h.mem.cell.congr rfl rfl rfl⟩
        · exact hd.same rfl rfl rfl (by simp [St.fpt, hret]) rfl
        · exact he.same rfl rfl rfl (by simp [St.fpt, hret]) rfl
      · simp at ht
    · simp at ht
  · simp at ht

end ZerologLintCtx
