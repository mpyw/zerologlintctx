import ZerologLintCtx.Loop

/-!
# A nested closure

A closure that is made and called in the body of another, and only called
there, is nested (`Prog.innerOk`). A call of it runs its body, and comes back
to the body that called it (`St.back`), while `ret` still says where that body
returns to in the function. Its body reads the variables that the body that
called it reads: the ones that body captured (`St.einst`).

The tracer reads a variable in its body by the walk back from each call
(`Prog.topOf`). The call is in a body, and a walk that gets to the entry of
that body goes on from where that body runs (`Guards.nestedRuns`), as
`yieldStored` goes on to `yieldFreeVar` for the variable that body captures.
`Prog.wfClo` lets a closure be one level deep, so the walk from where the body
runs is the walk of the function.

`MemAt` at the call is `MemAt` at the entry of the nested body
(`Prog.topOf_callIn`), and the body stores nothing, so `BackInv` keeps it at the
place after the call until the body returns there (`RunInv.retIn`).
-/

namespace ZerologLintCtx

open Verdict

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

/-! ## What a well formed program says of a nested closure -/

/-- The block of a call of a closure is in the function, or the closure is
nested. -/
theorem Prog.wf_callFn_inner {p : Prog} (h : p.wf = true) {blk : Block} {b i x e : Nat}
    (hb : p.blocks[b]? = some blk) (hi : blk.instrs[i]? = some x) (hop : p.ops[x]? = some (.callFn e)) :
    blk.clo = false ∨ p.innerOk e = true := by
  have h := Prog.wf_clo h
  unfold Prog.wfClo at h
  simp only [Bool.and_eq_true] at h
  have h1 := (List.all_eq_true.1 h.1.2) blk (List.mem_of_getElem? hb)
  simp only [Bool.and_eq_true] at h1
  have h2 := (List.all_eq_true.1 h1.2) x (List.mem_of_getElem? hi)
  simp only [hop, Bool.or_eq_true, Bool.not_eq_true'] at h2
  exact h2

/-- A closure whose body calls a closure is not nested. -/
theorem Prog.innerOk_false {p : Prog} {b cb : Nat} {blk : Block} (hcb : p.blocks[cb]? = some blk)
    (hin : cb ∈ p.blocksAfter b) {i x e : Nat} (hi : blk.instrs[i]? = some x)
    (hop : p.ops[x]? = some (.callFn e)) : p.innerOk b = false := by
  cases hk : p.innerOk b with
  | false => rfl
  | true =>
    unfold Prog.innerOk at hk
    simp only [Bool.and_eq_true] at hk
    have h1 := (List.all_eq_true.1 hk.2) cb hin
    simp only [hcb, Option.all_some] at h1
    have h2 := (List.all_eq_true.1 h1) x (List.mem_of_getElem? hi)
    simp [hop] at h2

/-- The top of a block of a closure, where the walk goes on from the calls of
the closure, is the same whether the walk from a call goes on from `top` or
`top'` of its block, when the two agree at each call. -/
theorem Prog.topOfW_congr {gd : Guards} {p : Prog} {P : Place} {E : List (List Out)}
    {top top' : Nat → List Out} {b : Nat}
    (h : ∀ site ∈ p.runSites gd b, p.siteOutW gd P top site = p.siteOutW gd P top' site) :
    p.topOfW gd P E top b = p.topOfW gd P E top' b := by
  have hf : ∀ (l : List (Nat × Nat)), (∀ site ∈ l, p.siteOutW gd P top site = p.siteOutW gd P top' site) →
      l.foldr (fun (site : Nat × Nat) acc => Out.union (p.siteOutW gd P top site) acc) [] =
        l.foldr (fun (site : Nat × Nat) acc => Out.union (p.siteOutW gd P top' site) acc) [] := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons q l ih =>
      intro hl
      simp only [List.foldr_cons]
      rw [hl q (List.mem_cons_self ..), ih fun site hs => hl site (List.mem_cons_of_mem _ hs)]
  unfold Prog.topOfW
  rw [hf _ h]

/-- The top of the block of a call of a closure, as `Prog.topOf` takes it, is
what the walk from the calls in the function finds: a block whose body calls a
closure is in a closure that is not nested, which is called in the function. -/
theorem Prog.topOf_callBlock {p : Prog} (hwf : p.wf = true) {P : Place} {E : List (List Out)}
    {b i x e : Nat} {cb : Block} (hcb : p.blocks[b]? = some cb) (hx : cb.instrs[i]? = some x)
    (hop : p.ops[x]? = some (.callFn e)) :
    p.topOf Guards.real P E b = p.topOfW Guards.real P E (p.topMain Guards.real E) b := by
  have hnr : Guards.real.nestedRuns = true := rfl
  unfold Prog.topOf
  simp only [hnr, ↓reduceIte]
  apply Prog.topOfW_congr
  intro site hsite
  have hat : Guards.real.atCalls = true := rfl
  have hac : Guards.real.allCalls = true := rfl
  simp only [Prog.runSites, hat, hac, ↓reduceIte] at hsite
  unfold Prog.callSites at hsite
  obtain ⟨y, -, hy⟩ := List.mem_filterMap.1 hsite
  cases hopy : p.ops[y]? with
  | none => simp [hopy] at hy
  | some op =>
    cases op with
    | callFn e' =>
      simp only [hopy] at hy
      split at hy
      · rename_i he'
        subst e'
        obtain ⟨sb, hsb, hy'⟩ := Prog.pointOf_instr hy
        have hnot : p.innerOk b = false :=
          Prog.innerOk_false hcb (mem_closeIter_of_mem _ (List.mem_singleton_self b)) hx hop
        have hsc : sb.clo = false := by
          rcases Prog.wf_callFn_inner hwf hsb hy' hopy with h1 | h1
          · exact h1
          · rw [hnot] at h1; cases h1
        simp only [Prog.siteOutW, hsb]
        congr 1
        unfold Prog.topOfW
        simp [hsb, hsc]
      · simp at hy
    | _ => simp [hopy] at hy

/-- A walk that gets to the entry of a nested closure goes on from each place in
a body that calls it, and from the entry of that body, from where it runs. -/
theorem Prog.topOf_callIn {p : Prog} (hwf : p.wf = true) {P : Place} {E : List (List Out)} {e x b i : Nat}
    (hop : p.ops[x]? = some (.callFn e)) (hpt : p.pointOf x = some (b, i))
    {o : Out} (ho : o ∈ p.outAt Guards.real P E b i) : o ∈ p.topOf Guards.real P E e := by
  obtain ⟨be, hbe, hcl, hpr⟩ := Prog.wf_call hwf hop
  have hsite : (b, i) ∈ p.callSites e := by
    unfold Prog.callSites
    refine List.mem_filterMap.2 ⟨x, List.mem_range.2 (List.getElem?_eq_some_iff.1 hop).1, ?_⟩
    simp [hop, hpt]
  obtain ⟨cb, hcb, hx⟩ := Prog.pointOf_instr hpt
  refine Prog.mem_topOf_site hbe hcl hpr hsite ?_
  simp only [Prog.outAt, hcb, Prog.topOf_callBlock hwf hcb hx hop] at ho
  simpa [Prog.siteOutW, hcb] using ho

/-! ## Where a nested closure returns to -/

/-- A nested closure that runs returns to a point of the body that called it,
and what each cell holds is among what the walk finds there. -/
structure BackInv (p : Prog) (s : St) : Prop where
  back : ∀ g, s.back = some g → s.ret ≠ none ∧ p.cloOf g.blk = true ∧ MemAt p s g.blk g.idx

theorem BackInv.init (p : Prog) (iv orc : List Nat) : BackInv p (p.initSt iv orc) :=
  ⟨fun g hg => by simp [Prog.initSt] at hg⟩

/-- A step that is not in a nested closure, or that leaves memory and the
instances it reads as they are. -/
theorem BackInv.step_of {p : Prog} {s t : St} (h : BackInv p s)
    (hor : t.back = none ∨ (t.back = s.back ∧ t.ret = s.ret ∧ t.mem = s.mem ∧ t.einst = s.einst ∧ t.iv = s.iv)) :
    BackInv p t := by
  refine ⟨fun g hg => ?_⟩
  rcases hor with hn | ⟨hb, hr, hm, hi, hv⟩
  · rw [hn] at hg; cases hg
  · rw [hb] at hg
    obtain ⟨h1, h2, h3⟩ := h.back g hg
    exact ⟨hr ▸ h1, h2, h3.congr hm hi hv⟩

/-- In the function, no nested closure runs. -/
theorem BackInv.none_of {p : Prog} {s : St} (h : BackInv p s) (hret : s.ret = none) : s.back = none := by
  cases hb : s.back with
  | none => rfl
  | some g => exact absurd hret (h.back g hb).1

/-- The body of a closure that escaped runs from the function, where no nested
closure runs. -/
theorem BackInv.escRun {p : Prog} {s t : St} (h : BackInv p s) (ht : t ∈ p.escRuns s) : BackInv p t := by
  unfold Prog.escRuns at ht
  split at ht
  · rename_i hret
    obtain ⟨c, -, ht⟩ := List.mem_filterMap.1 ht
    split at ht
    · split at ht
      · simp only [Option.some.injEq] at ht
        subst ht
        exact h.step_of (Or.inl (h.none_of hret))
      · simp at ht
    · simp at ht
  · simp at ht

/-- A call of a nested closure. The run goes to its body, and what the walk finds
from the call is among what it finds from the entry of the body
(`Prog.topOf_callIn`). `back` keeps the place after the call, with memory as it
is now. -/
theorem RunInv.callIn {p : Prog} {s : St} (hwf : p.wf = true) (h : RunInv p s) {b : Block} {x e : Nat}
    (hb : p.blocks[s.blk]? = some b) (hi : b.instrs[s.idx]? = some x)
    (hop : p.ops[x]? = some (.callFn e)) (hpt : p.pointOf x = some (s.blk, s.idx))
    {f : Frame} (hret : s.ret = some f) :
    RunInv p { s with blk := e, idx := 0, prev := s.blk, back := some ⟨s.blk, s.idx + 1, s.prev⟩ } ∧
      BackInv p { s with blk := e, idx := 0, prev := s.blk, back := some ⟨s.blk, s.idx + 1, s.prev⟩ } := by
  obtain ⟨be, hbe, hcl, hpr⟩ := Prog.wf_call hwf hop
  have hc : p.cloOf s.blk = true := by
    cases hcb : p.cloOf s.blk with
    | true => rfl
    | false => exact absurd (h.clo.2 hcb) (by simp [hret])
  have hnext : MemAt p s s.blk (s.idx + 1) := by
    intro P E l hP hE hD
    have hout : p.outAt Guards.real P E s.blk (s.idx + 1) =
        (p.effG Guards.real P x).apply (p.outAt Guards.real P E s.blk s.idx) :=
      Prog.outAt_succ hb hi
    have hskip : p.effG Guards.real P x = .skip := by
      apply Prog.effG_skip
      · intro a v hh; rw [hop] at hh; cases hh
      · intro hh; rw [hop] at hh; cases hh
    rw [hout, hskip]
    exact h.mem.cell P E l hP hE hD
  refine ⟨⟨h.prov, ⟨?_⟩, h.log.of_ext rfl rfl rfl (new := []) (by simp), ?_,
    h.frame_keep rfl rfl rfl rfl, h.cap.keep rfl rfl (new := []) (by simp)⟩,
    ⟨fun g hg => ⟨by simp [hret], ?_, ?_⟩⟩⟩
  · intro P E l hP hE hD
    have carry : ∀ o, o ∈ p.outAt Guards.real P E s.blk s.idx → o ∈ p.outAt Guards.real P E e 0 := by
      intro o ho
      have := Prog.topOf_callIn hwf (E := E) hop hpt ho
      simpa [Prog.outAt, hbe, Prog.walkFrom] using this
    rcases h.mem.cell P E l hP hE hD with ⟨c, hc, ho⟩ | ⟨hn, ho⟩
    · exact Or.inl ⟨c, hc, carry _ ho⟩
    · exact Or.inr ⟨hn, carry _ ho⟩
  · simp [Prog.cloOf, hbe, hcl, hret]
  · simp only [Option.some.injEq] at hg
    subst hg
    exact hc
  · simp only [Option.some.injEq] at hg
    subst hg
    exact hnext.congr rfl rfl rfl

/-- The body of a nested closure returns, to where the run was in the body that
called it. -/
theorem RunInv.retIn {p : Prog} {s : St} (h : RunInv p s) (hk : BackInv p s) {g : Frame}
    (hg : s.back = some g) :
    RunInv p { s with blk := g.blk, idx := g.idx, prev := g.prev, back := none } := by
  obtain ⟨hr, hc, hm⟩ := hk.back g hg
  refine ⟨h.prov, ⟨hm.congr rfl rfl rfl⟩, h.log.of_ext rfl rfl rfl (new := []) (by simp), ?_,
    h.frame_keep rfl rfl rfl rfl, h.cap.keep rfl rfl (new := []) (by simp)⟩
  exact ⟨fun h0 => absurd h0 hr, fun h0 => absurd (hc.symm.trans h0) (by decide)⟩

end ZerologLintCtx
