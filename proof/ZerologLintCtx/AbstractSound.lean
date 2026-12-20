import ZerologLintCtx.Abstract
import ZerologLintCtx.Memory
import ZerologLintCtx.InPlaceGhost

/-!
# Soundness of the abstract domain (#454, step 5)

The proof of `Abstract.Soundness`, in the order the redesign states
it: a concretization relation between a run state and an abstract
state, preserved by each transfer, by the join, and by the fixpoint
(Park induction). This file is built up lemma by lemma; what is here
is what is proved, and `proof/INVARIANTS.md` records the reach of it
exactly. Nothing here weakens `verify.sh`, and no part of the
statement is assumed: a hypothesis the proof needs is named where it
is used, with the condition the Go domain must keep.

The fixpoint part needs no monotonicity of the whole flow: the strong
updates are not monotone on arbitrary states — a `Ctx` call whose
receiver may hold nothing yet replaces nothing, and the same call
with the receiver known to hold one object replaces its provenance,
dropping what was there. What the proof uses is monotonicity where
the receiver is known to hold a token, which a run that reaches the
call gives, and, for a store, where the address is known to hold its
cell's token, which a closed state gives (`place_addr_token`): the
derived values of an address chain are in every state the flow
equations do not grow. Park induction is then: a component of the
flow at the least fixpoint is below that component at every
pre-fixpoint, hence below the pre-fixpoint, hence below the least
fixpoint (`component_le_abstractStates`).
-/

namespace ZerologLintCtx

namespace Abstract

open Classical

/-! ## The order and the join -/

theorem AState.le_trans {a b c : AState} (hab : a.le b) (hbc : b.le c) :
    a.le c :=
  ⟨fun v t h => hbc.1 v t (hab.1 v t h),
   fun x t h => hbc.2.1 x t (hab.2.1 x t h),
   fun o q h => hbc.2.2.1 o q (hab.2.2.1 o q h),
   fun v k h => hbc.2.2.2.1 v k (hab.2.2.2.1 v k h),
   fun v h => hbc.2.2.2.2 v (hab.2.2.2.2 v h)⟩

theorem AState.join_le {a b c : AState} (ha : a.le c) (hb : b.le c) :
    (a.join b).le c :=
  ⟨fun v t h => h.elim (ha.1 v t) (hb.1 v t),
   fun x t h => h.elim (ha.2.1 x t) (hb.2.1 x t),
   fun o q h => h.elim (ha.2.2.1 o q) (hb.2.2.1 o q),
   fun v k h => h.elim (ha.2.2.2.1 v k) (hb.2.2.2.1 v k),
   fun v h => h.elim (ha.2.2.2.2 v) (hb.2.2.2.2 v)⟩

theorem AState.join_mono {a a' b b' : AState} (ha : a.le a')
    (hb : b.le b') : (a.join b).le (a'.join b') :=
  join_le (le_trans ha (le_join_left a' b'))
    (le_trans hb (le_join_right a' b'))

/-- The join of a list is above each state in it, and below a state
above each of them. -/
theorem AState.le_foldl_join {acc : AState} (l : List AState) :
    acc.le (l.foldl join acc) := by
  induction l generalizing acc with
  | nil => exact le_refl acc
  | cons a l ih => exact le_trans (le_join_left acc a) ih

theorem AState.le_foldl_join_of_mem {l : List AState} {acc a : AState}
    (h : a ∈ l) : a.le (l.foldl join acc) := by
  induction l generalizing acc with
  | nil => cases h
  | cons b l ih =>
    cases h with
    | head => exact le_trans (le_join_right acc _) (le_foldl_join l)
    | tail _ h => exact ih h

theorem AState.le_joinList_of_mem {a : AState} {l : List AState}
    (h : a ∈ l) : a.le (joinList l) :=
  le_foldl_join_of_mem h

theorem AState.foldl_join_le {l : List AState} {acc c : AState}
    (hacc : acc.le c) (h : ∀ x ∈ l, x.le c) :
    (l.foldl join acc).le c := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons b l ih =>
    exact ih (join_le hacc (h b (by simp)))
      (fun x hx => h x (List.mem_cons_of_mem b hx))

theorem AState.joinList_le {l : List AState} {c : AState}
    (h : ∀ a ∈ l, a.le c) : (joinList l).le c :=
  foldl_join_le (bot_le c) h

/-! ## Park induction

`abstractStates p pt` is the intersection of the pre-fixpoints at
`pt`: below every pre-fixpoint there, and a state below every
pre-fixpoint there is below it. -/

theorem abstractStates_le_preFix {p : Prog} {X : Point → AState}
    (hX : PreFix p X) (pt : Point) : (abstractStates p pt).le (X pt) :=
  ⟨fun v t h => h (X pt) ⟨X, hX, rfl⟩,
   fun c t h => h (X pt) ⟨X, hX, rfl⟩,
   fun o q h => h (X pt) ⟨X, hX, rfl⟩,
   fun v k h => h (X pt) ⟨X, hX, rfl⟩,
   fun v h => h (X pt) ⟨X, hX, rfl⟩⟩

theorem le_abstractStates_of_forall_preFix {p : Prog} {Y : AState}
    {pt : Point} (h : ∀ X, PreFix p X → Y.le (X pt)) :
    Y.le (abstractStates p pt) :=
  ⟨fun v t hv s hs => by
     obtain ⟨X, hX, rfl⟩ := hs; exact (h X hX).1 v t hv,
   fun c t hc s hs => by
     obtain ⟨X, hX, rfl⟩ := hs; exact (h X hX).2.1 c t hc,
   fun o q ho s hs => by
     obtain ⟨X, hX, rfl⟩ := hs; exact (h X hX).2.2.1 o q ho,
   fun v k hv s hs => by
     obtain ⟨X, hX, rfl⟩ := hs; exact (h X hX).2.2.2.1 v k hv,
   fun v hv s hs => by
     obtain ⟨X, hX, rfl⟩ := hs; exact (h X hX).2.2.2.2 v hv⟩

/-- A component of the flow equations at the least fixpoint, that is
monotone in the states and below the flow at every pre-fixpoint, is
below the least fixpoint. This is the Park step each contribution to
a point takes: the derived values, the initial state, the transfer
of the instruction before the point, the edges into a block, and the
writes of the escaping bodies. -/
theorem component_le_abstractStates {p : Prog} {pt : Point}
    {comp : (Point → AState) → AState}
    (hmono : ∀ X, PreFix p X → (comp (abstractStates p)).le (comp X))
    (hflow : ∀ X, (comp X).le (flow p X pt)) :
    (comp (abstractStates p)).le (abstractStates p pt) :=
  le_abstractStates_of_forall_preFix fun X hX =>
    AState.le_trans (hmono X hX)
      (AState.le_trans (hflow X) (hX pt))

/-! ## The components of the flow

Each contribution to `flow p X pt` is below it, by the joins it is
made of. -/

theorem derived_le_flow (p : Prog) (X : Point → AState) (pt : Point) :
    (derivedState p (X pt)).le (flow p X pt) := by
  unfold flow
  exact AState.le_trans (AState.le_join_left _ _)
    (AState.le_trans (AState.le_join_left _ _)
      (AState.le_trans (AState.le_join_left _ _)
        (AState.le_join_left _ _)))

theorem initial_le_flow (p : Prog) (X : Point → AState) :
    initialState.le (flow p X (0, 0)) := by
  unfold flow
  simp only [if_true]
  exact AState.le_trans (AState.le_join_right _ _)
    (AState.le_trans (AState.le_join_left _ _)
      (AState.le_trans (AState.le_join_left _ _)
        (AState.le_join_left _ _)))

/-- The transfer of the instruction before a point is below the flow
at that point, with the writes of a called closure's body joined
after its call. -/
theorem sequential_le_flow {p : Prog} {X : Point → AState} {b i x : Nat}
    (hx : (instrsOf p b)[i]? = some x) :
    (transfer p (X (b, i)) x).le (flow p X (b, i + 1)) := by
  unfold flow
  simp only [hx]
  refine AState.le_trans ?_
    (AState.le_trans (AState.le_join_right _ _)
      (AState.le_trans (AState.le_join_left _ _)
        (AState.le_join_left _ _)))
  match h : p.ops[x]? with
  | some (.callFn e) =>
    simp only [h]
    exact AState.le_join_left _ _
  | some (.unknown) => simp only [h]; exact AState.le_refl _
  | some (.nilConst) => simp only [h]; exact AState.le_refl _
  | some (.call _ _ _) => simp only [h]; exact AState.le_refl _
  | some (.phi _) => simp only [h]; exact AState.le_refl _
  | some (.litParam _) => simp only [h]; exact AState.le_refl _
  | some (.litCall _ _) => simp only [h]; exact AState.le_refl _
  | some (.root _) => simp only [h]; exact AState.le_refl _
  | some (.fieldAddr _ _) => simp only [h]; exact AState.le_refl _
  | some (.indexAddr _ _) => simp only [h]; exact AState.le_refl _
  | some (.store _ _) => simp only [h]; exact AState.le_refl _
  | some (.load _) => simp only [h]; exact AState.le_refl _
  | some (.mkClosure _) => simp only [h]; exact AState.le_refl _
  | some (.deferFn _) => simp only [h]; exact AState.le_refl _
  | none =>
    simp only [h]
    exact AState.le_refl _

theorem bodyExits_le_flow {p : Prog} {X : Point → AState} {b i x e : Nat}
    (hx : (instrsOf p b)[i]? = some x) (hop : p.ops[x]? = some (.callFn e)) :
    (exitsJoin p X (bodyBlocks p e)).le (flow p X (b, i + 1)) := by
  unfold flow
  simp only [hx, hop]
  exact AState.le_trans (AState.le_join_right _ _)
    (AState.le_trans (AState.le_join_right _ _)
      (AState.le_trans (AState.le_join_left _ _)
        (AState.le_join_left _ _)))

theorem entry_le_flow (p : Prog) (X : Point → AState) (b : Nat) :
    (AState.joinList
      ((((p.blocks[b]?).map (·.preds)).getD []).map fun q =>
        enterBlock p q b (X (exitPoint p q)))).le (flow p X (b, 0)) := by
  unfold flow
  refine AState.le_trans ?_ (AState.le_join_left _ _)
  by_cases h : (closureEntries p).contains b
  · simp only [h, if_true]
    exact AState.le_trans (AState.le_join_left _ _)
      (AState.le_join_right _ _)
  · simp only [h, Bool.false_eq_true, if_false]
    exact AState.le_join_right _ _

theorem closureEntry_le_flow {p : Prog} {X : Point → AState} {b : Nat}
    (h : (closureEntries p).contains b = true) :
    (closureEntryState p X b).le (flow p X (b, 0)) := by
  unfold flow
  simp only [h, if_true]
  exact AState.le_trans (AState.le_join_right _ _)
    (AState.le_trans (AState.le_join_right _ _)
      (AState.le_join_left _ _))

theorem escapingWrites_le_flow (p : Prog) (X : Point → AState)
    (pt : Point) : (escapingWrites p X).le (flow p X pt) := by
  unfold flow
  exact AState.le_join_right _ _

/-! ## Closed states

A state is closed when the derived values of the ids that are not
instructions are already in it. Every state of a pre-fixpoint is
closed, and so is the least fixpoint, since the derived part is
monotone. -/

/-- The derived values are in the state. -/
def Closed (p : Prog) (s : AState) : Prop := (derivedState p s).le s

theorem selTokens_mono {v v' : AVal} (h : ∀ t, v t → v' t) (sel : Sel) :
    ∀ t, selTokens v sel t → selTokens v' sel t := by
  intro t ht
  rcases ht with ⟨c, hc, rfl⟩ | ⟨o, ho, rfl⟩ | ⟨hu, rfl⟩ | ⟨hn, rfl⟩
  · exact Or.inl ⟨c, h _ hc, rfl⟩
  · exact Or.inr (Or.inl ⟨o, h _ ho, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h _ hu, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h _ hn, rfl⟩))

theorem derivedState_mono {p : Prog} {s s' : AState} (h : s.le s') :
    (derivedState p s).le (derivedState p s') := by
  refine ⟨?_, fun c t hc => hc.elim, fun o q ho => ho.elim, ?_, ?_⟩
  · intro x t ht
    unfold derivedState at ht ⊢
    simp only [] at ht ⊢
    unfold derivedVals at ht ⊢
    match hop : p.ops[x]? with
    | some (.root true) => simpa [hop] using ht
    | some (.root false) => simpa [hop] using ht
    | some (.fieldAddr b k) =>
      simp only [hop] at ht ⊢
      exact selTokens_mono (h.1 b) _ t ht
    | some (.indexAddr b ix) =>
      simp only [hop] at ht ⊢
      exact selTokens_mono (h.1 b) _ t ht
    | some (.litParam args) =>
      simp only [hop] at ht ⊢
      obtain ⟨a, ha, hta⟩ := ht
      exact ⟨a, ha, h.1 a t hta⟩
    | some (.unknown) => simpa [hop] using ht
    | some (.nilConst) => simpa [hop] using ht
    | some (.call _ _ _) => simpa [hop] using ht
    | some (.phi _) => simpa [hop] using ht
    | some (.litCall _ _) => simpa [hop] using ht
    | some (.store _ _) => simpa [hop] using ht
    | some (.load _) => simpa [hop] using ht
    | some (.mkClosure _) => simpa [hop] using ht
    | some (.callFn _) => simpa [hop] using ht
    | some (.deferFn _) => simpa [hop] using ht
    | none => simpa [hop] using ht
  · intro x k hk
    unfold derivedState at hk ⊢
    simp only [] at hk ⊢
    unfold derivedCtx at hk ⊢
    match hop : p.ops[x]? with
    | some (.litParam args) =>
      simp only [hop] at hk ⊢
      obtain ⟨a, ha, hka⟩ := hk
      exact ⟨a, ha, h.2.2.2.1 a k hka⟩
    | some (.unknown) => simpa [hop] using hk
    | some (.nilConst) => simpa [hop] using hk
    | some (.call _ _ _) => simpa [hop] using hk
    | some (.phi _) => simpa [hop] using hk
    | some (.litCall _ _) => simpa [hop] using hk
    | some (.root _) => simpa [hop] using hk
    | some (.fieldAddr _ _) => simpa [hop] using hk
    | some (.indexAddr _ _) => simpa [hop] using hk
    | some (.store _ _) => simpa [hop] using hk
    | some (.load _) => simpa [hop] using hk
    | some (.mkClosure _) => simpa [hop] using hk
    | some (.callFn _) => simpa [hop] using hk
    | some (.deferFn _) => simpa [hop] using hk
    | none => simpa [hop] using hk
  · intro x hx
    unfold derivedState at hx ⊢
    simp only [] at hx ⊢
    unfold derivedDefs at hx ⊢
    match hop : p.ops[x]? with
    | some (.root false) => simpa [hop] using hx
    | some (.fieldAddr b _) =>
      simp only [hop] at hx ⊢; exact h.2.2.2.2 b hx
    | some (.indexAddr b _) =>
      simp only [hop] at hx ⊢; exact h.2.2.2.2 b hx
    | some (.litParam args) =>
      simp only [hop] at hx ⊢
      obtain ⟨a, ha, hda⟩ := hx
      exact ⟨a, ha, h.2.2.2.2 a hda⟩
    | some (.unknown) => simpa [hop] using hx
    | some (.nilConst) => simpa [hop] using hx
    | some (.call _ _ _) => simpa [hop] using hx
    | some (.phi _) => simpa [hop] using hx
    | some (.litCall _ _) => simpa [hop] using hx
    | some (.root true) => simpa [hop] using hx
    | some (.store _ _) => simpa [hop] using hx
    | some (.load _) => simpa [hop] using hx
    | some (.mkClosure _) => simpa [hop] using hx
    | some (.callFn _) => simpa [hop] using hx
    | some (.deferFn _) => simpa [hop] using hx
    | none => simpa [hop] using hx

theorem closed_preFix {p : Prog} {X : Point → AState} (hX : PreFix p X)
    (pt : Point) : Closed p (X pt) :=
  AState.le_trans (derived_le_flow p X pt) (hX pt)

theorem closed_abstractStates (p : Prog) (pt : Point) :
    Closed p (abstractStates p pt) :=
  component_le_abstractStates
    (fun X hX => derivedState_mono (abstractStates_le_preFix hX pt))
    (fun X => derived_le_flow p X pt)

/-- The address token of the place an address names is in a closed
state: the derived values of the chain of selections are in it, from
the root out. This is what the strong store rests on: a store whose
address may hold another cell in a larger state was already weak, or
held that cell alone in the smaller. -/
theorem place_addr_token {p : Prog} {s : AState} (hs : Closed p s)
    {a r : Nat} {path : List Sel} {known : Bool}
    (hplace : p.place a = some ⟨r, path⟩)
    (hroot : p.ops[r]? = some (.root known)) :
    s.vals a (.addr ⟨if known then .site r else .unknown r (.other 0),
      path⟩) := by
  have hderived : ∀ x t, derivedVals p s x t → s.vals x t :=
    fun x t ht => hs.1 x t ht
  -- Induction on the fuel of placeOf, from the root out.
  have key : ∀ (f a r : Nat) (path : List Sel) (known : Bool),
      p.placeOf f a = some ⟨r, path⟩ →
      p.ops[r]? = some (.root known) →
      s.vals a (.addr ⟨if known then .site r else .unknown r (.other 0),
        path⟩) := by
    intro f
    induction f with
    | zero => intro a r path known h; simp [Prog.placeOf] at h
    | succ f ih =>
      intro a r path known hplace hroot
      unfold Prog.placeOf at hplace
      match hop : p.ops[a]? with
      | some (.root k) =>
        simp only [hop, Option.some.injEq] at hplace
        obtain ⟨rfl, rfl⟩ := hplace
        rw [hop] at hroot
        simp only [Option.some.injEq, Op.root.injEq] at hroot
        subst hroot
        apply hderived
        cases k <;> simp [derivedVals, hop]
      | some (.fieldAddr b k) =>
        simp only [hop, Option.map_eq_some_iff] at hplace
        obtain ⟨⟨r', path'⟩, hb, hEq⟩ := hplace
        have hr : r' = r := congrArg Place.root hEq
        have hpath : path = path' ++ [.fld k] :=
          (congrArg Place.path hEq).symm
        subst hpath
        have hb' := ih b r' path' known hb (hr.symm ▸ hroot)
        rw [hr] at hb'
        apply hderived
        unfold derivedVals
        simp only [hop]
        exact Or.inl ⟨_, hb', rfl⟩
      | some (.indexAddr b ix) =>
        simp only [hop, Option.map_eq_some_iff] at hplace
        obtain ⟨⟨r', path'⟩, hb, hEq⟩ := hplace
        have hr : r' = r := congrArg Place.root hEq
        have hpath : path = path' ++ [.elem ix] :=
          (congrArg Place.path hEq).symm
        subst hpath
        have hb' := ih b r' path' known hb (hr.symm ▸ hroot)
        rw [hr] at hb'
        apply hderived
        unfold derivedVals
        simp only [hop]
        exact Or.inl ⟨_, hb', rfl⟩
      | some (.unknown) => simp only [hop] at hplace; cases hplace
      | some (.nilConst) => simp only [hop] at hplace; cases hplace
      | some (.call _ _ _) => simp only [hop] at hplace; cases hplace
      | some (.phi _) => simp only [hop] at hplace; cases hplace
      | some (.litParam _) => simp only [hop] at hplace; cases hplace
      | some (.litCall _ _) => simp only [hop] at hplace; cases hplace
      | some (.store _ _) => simp only [hop] at hplace; cases hplace
      | some (.load _) => simp only [hop] at hplace; cases hplace
      | some (.mkClosure _) => simp only [hop] at hplace; cases hplace
      | some (.callFn _) => simp only [hop] at hplace; cases hplace
      | some (.deferFn _) => simp only [hop] at hplace; cases hplace
      | none => simp only [hop] at hplace; cases hplace
  exact key p.ops.length a r path known hplace hroot

/-! ## Monotonicity of the transfers

A transfer is monotone in the state, with two conditions the strong
updates ask: a store's address holds its cell's token in the smaller
state, which `Closed` gives, and a `Ctx` or `Discard` call's receiver
holds a token there, which a run that reaches the call gives. Without
the second, a receiver that may hold nothing replaces nothing, and
the same call in a larger state replaces the provenance, dropping
what was there. -/

theorem AState.setVal_mono {s s' : AState} {x : Nat} {v v' : AVal}
    (h : s.le s') (hv : ∀ t, v t → v' t) :
    (s.setVal x v).le (s'.setVal x v') := by
  refine ⟨?_, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
  · intro y t ht
    unfold AState.setVal at ht ⊢
    simp only [] at ht ⊢
    by_cases hy : y = x
    · simp only [hy, if_true] at ht ⊢; exact hv t ht
    · simp only [hy, if_false] at ht ⊢; exact h.1 y t ht
  · intro y hy
    unfold AState.setVal at hy ⊢
    simp only [] at hy ⊢
    rcases hy with hy | rfl
    · exact Or.inl (h.2.2.2.2 y hy)
    · exact Or.inr rfl

theorem AState.setCtx_mono {s s' : AState} {x : Nat} {v v' : CtxVal}
    (h : s.le s') (hv : ∀ k, v k → v' k) :
    (s.setCtx x v).le (s'.setCtx x v') := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_, h.2.2.2.2⟩
  intro y k hk
  unfold AState.setCtx at hk ⊢
  simp only [] at hk ⊢
  by_cases hy : y = x
  · simp only [hy, if_true] at hk ⊢; exact hv k hk
  · simp only [hy, if_false] at hk ⊢; exact h.2.2.2.1 y k hk

theorem AState.joinProv_mono {s s' : AState} {o : AObj}
    {ps ps' : ProvSet} (h : s.le s') (hps : ∀ q, ps q → ps' q) :
    (s.joinProv o ps).le (s'.joinProv o ps') := by
  refine ⟨h.1, h.2.1, ?_, h.2.2.2.1, h.2.2.2.2⟩
  intro o' q hq
  unfold AState.joinProv at hq ⊢
  simp only [] at hq ⊢
  rcases hq with hq | ⟨rfl, hq⟩
  · exact Or.inl (h.2.2.1 o' q hq)
  · exact Or.inr ⟨rfl, hps q hq⟩

theorem ReachTok_mono {p : Prog} {s s' : AState} (h : s.le s') {t : Token}
    (ht : ReachTok p s t) : ReachTok p s' t := by
  induction ht with
  | val hdefs hvals => exact .val (h.2.2.2.2 _ hdefs) (h.1 _ _ hvals)
  | cell _ halias hcell ih => exact .cell ih halias (h.2.1 _ _ hcell)

theorem havoc_mono {p : Prog} {s s' : AState} (h : s.le s') :
    (havoc p s).le (havoc p s') := by
  refine ⟨h.1, ?_, ?_, h.2.2.2.1, h.2.2.2.2⟩
  · intro q t hq
    unfold havoc at hq ⊢
    simp only [] at hq ⊢
    rcases hq with hq | ⟨hw, rfl⟩
    · exact Or.inl (h.2.1 q t hq)
    · refine Or.inr ⟨?_, rfl⟩
      rcases hw with ⟨c, hc, hcover⟩ | hc
      · exact Or.inl ⟨c, ReachTok_mono h hc, hcover⟩
      · exact Or.inr (ReachTok_mono h hc)
  · intro o q ho
    unfold havoc at ho ⊢
    simp only [] at ho ⊢
    rcases ho with ho | ⟨hw, rfl⟩
    · exact Or.inl (h.2.2.1 o q ho)
    · refine Or.inr ⟨?_, rfl⟩
      rcases hw with ⟨o', ho', halias⟩ | ho'
      · exact Or.inl ⟨o', ReachTok_mono h ho', halias⟩
      · exact Or.inr (ReachTok_mono h ho')

theorem loadTokens_mono {s s' : AState} {v v' : AVal} (h : s.le s')
    (hv : ∀ t, v t → v' t) :
    ∀ t, loadTokens s v t → loadTokens s' v' t := by
  intro t ht
  unfold loadTokens at ht ⊢
  rcases ht with ⟨c, hc, hcell⟩ | ⟨hu, rfl⟩
  · exact Or.inl ⟨c, hv _ hc, h.2.1 c t hcell⟩
  · refine Or.inr ⟨?_, rfl⟩
    rcases hu with hu | hu
    · exact Or.inl (hv _ hu)
    · exact Or.inr (hv _ hu)

/-- A store to a cell covers itself. -/
theorem sel_cover_self (sel : Sel) : Sel.cover sel sel ≠ .none := by
  cases sel with
  | fld k => simp [Sel.cover, Sel.coverWith]
  | elem ix =>
    cases ix with
    | const k => simp [Sel.cover, Sel.coverWith, Ix.cover]
    | once j => simp [Sel.cover, Sel.coverWith, Ix.cover]
    | many => simp [Sel.cover, Sel.coverWith, Ix.cover]

theorem place_cover_self (path : List Sel) :
    Place.cover ⟨0, path⟩ ⟨0, path⟩ ≠ .none := by
  unfold Place.cover Place.coverWith
  rw [if_neg (by simp)]
  have key : ∀ (l : List Sel) (acc : Cover), acc ≠ .none →
      (List.zip l l).foldl
        (fun c ab => c.meet (Sel.coverWith Ix.cover ab.1 ab.2)) acc ≠
        .none := by
    intro l
    induction l with
    | nil => intro acc hacc; exact hacc
    | cons sel l ih =>
      intro acc hacc
      simp only [List.zip_cons_cons, List.foldl_cons]
      apply ih
      have hsel := sel_cover_self sel
      cases acc <;> cases hsel' : Sel.cover sel sel <;>
        simp_all [Cover.meet]
  exact key path .must (by simp)

theorem cellCover_self (p : Prog) (c : ACell) :
    cellCover p c c ≠ .none := by
  unfold cellCover
  simp only [if_true]
  exact place_cover_self c.path

/-- What `strongStore` names: the place of the address, its root, and
the cell of that root at that path. -/
theorem strongStore_place {p : Prog} {a : Nat} {c : ACell}
    (h : strongStore p a = some c) :
    ∃ r path known, p.place a = some ⟨r, path⟩ ∧
      p.ops[r]? = some (.root known) ∧
      c = ⟨if known then .site r else .unknown r (.other 0), path⟩ := by
  unfold strongStore at h
  match hplace : p.place a with
  | none => simp [hplace] at h
  | some ⟨r, path⟩ =>
    simp only [hplace] at h
    split at h
    · cases h
    · split at h
      · simp at h
        exact ⟨r, path, true, rfl, by assumption, h.2.symm⟩
      · exact ⟨r, path, false, rfl, by assumption, by simpa using h.symm⟩
      · cases h

theorem storeTokens_mono {p : Prog} {s s' : AState} {a : Nat}
    {v v' : AVal} (hs : Closed p s) (h : s.le s')
    (hv : ∀ t, v t → v' t) :
    (storeTokens p s a v).le (storeTokens p s' a v') := by
  have hweak : ∀ q t,
      (s.cells q t ∨
        (∃ c, s.vals a (.addr c) ∧ cellCover p c q ≠ .none ∧ v t) ∨
        ((s.vals a .unknown ∨ s.vals a .nil) ∧ v t)) →
      (s'.cells q t ∨
        (∃ c, s'.vals a (.addr c) ∧ cellCover p c q ≠ .none ∧ v' t) ∨
        ((s'.vals a .unknown ∨ s'.vals a .nil) ∧ v' t)) := by
    intro q t hq
    rcases hq with hq | ⟨c, hc, hcover, hvt⟩ | ⟨hu, hvt⟩
    · exact Or.inl (h.2.1 q t hq)
    · exact Or.inr (Or.inl ⟨c, h.1 a _ hc, hcover, hv t hvt⟩)
    · refine Or.inr (Or.inr ⟨?_, hv t hvt⟩)
      rcases hu with hu | hu
      · exact Or.inl (h.1 a _ hu)
      · exact Or.inr (h.1 a _ hu)
  have hvals : (storeTokens p s a v).vals = s.vals ∧
      (storeTokens p s' a v').vals = s'.vals ∧
      (storeTokens p s a v).prov = s.prov ∧
      (storeTokens p s' a v').prov = s'.prov ∧
      (storeTokens p s a v).ctx = s.ctx ∧
      (storeTokens p s' a v').ctx = s'.ctx ∧
      (storeTokens p s a v).defs = s.defs ∧
      (storeTokens p s' a v').defs = s'.defs := by
    unfold storeTokens
    match strongStore p a with
    | none => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | some c => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y t ht
    rw [hvals.1] at ht
    rw [hvals.2.1]
    exact h.1 y t ht
  · intro q t hq
    unfold storeTokens at hq ⊢
    simp only [] at hq ⊢
    match hstrong : strongStore p a with
    | none =>
      simp only [hstrong] at hq ⊢
      exact hweak q t hq
    | some c =>
      simp only [hstrong] at hq ⊢
      by_cases hq' : q = c
      · rw [hq'] at hq ⊢
        by_cases hexact' : ∀ t, s'.vals a t ↔ t = .addr c
        · rw [if_pos ⟨rfl, hexact'⟩]
          by_cases hexact : ∀ t, s.vals a t ↔ t = .addr c
          · rw [if_pos ⟨rfl, hexact⟩] at hq
            exact hv t hq
          · -- The address holds its cell's token in the closed smaller
            -- state, and only that token in the larger, so it holds
            -- that token alone in the smaller too.
            exfalso
            apply hexact
            obtain ⟨r, path, known, hplace, hroot, rfl⟩ :=
              strongStore_place hstrong
            have haddr := place_addr_token hs hplace hroot
            intro t
            constructor
            · intro ht
              exact (hexact' t).1 (h.1 a t ht)
            · intro ht
              rw [ht]
              exact haddr
        · rw [if_neg (fun hc => hexact' hc.2)]
          by_cases hexact : ∀ t, s.vals a t ↔ t = .addr c
          · rw [if_pos ⟨rfl, hexact⟩] at hq
            refine Or.inr (Or.inl ⟨c, ?_, cellCover_self p c, hv t hq⟩)
            exact h.1 a _ ((hexact (.addr c)).2 rfl)
          · rw [if_neg (fun hc => hexact hc.2)] at hq
            exact hweak c t hq
      · simp only [hq', false_and, if_false] at hq ⊢
        exact hweak q t hq
  · intro o q ho
    rw [hvals.2.2.1] at ho
    rw [hvals.2.2.2.1]
    exact h.2.2.1 o q ho
  · intro y k hk
    rw [hvals.2.2.2.2.1] at hk
    rw [hvals.2.2.2.2.2.1]
    exact h.2.2.2.1 y k hk
  · intro y hy
    rw [hvals.2.2.2.2.2.2.1] at hy
    rw [hvals.2.2.2.2.2.2.2]
    exact h.2.2.2.2 y hy

/-- The provenances a call derives are monotone in the state it is
made from. -/
theorem dropProvs_mono {ps ps' : ProvSet} (h : ∀ q, ps q → ps' q) :
    ∀ q, dropProvs ps q → dropProvs ps' q := by
  intro q hq
  unfold dropProvs at hq ⊢
  rcases hq with ⟨rfl, hq⟩ | ⟨rfl, hq⟩ | ⟨rfl, hq⟩
  · refine Or.inl ⟨rfl, ?_⟩
    rcases hq with hq | hq
    · exact Or.inl (h _ hq)
    · exact Or.inr (h _ hq)
  · refine Or.inr (Or.inl ⟨rfl, ?_⟩)
    rcases hq with hq | hq | hq | hq | hq
    · exact Or.inl (h _ hq)
    · exact Or.inr (Or.inl (h _ hq))
    · exact Or.inr (Or.inr (Or.inl (h _ hq)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (h _ hq))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (h _ hq))))
  · exact Or.inr (Or.inr ⟨rfl, h _ hq⟩)

theorem setCtxProvs_mono {src : Provenance} {ctx : CtxVal}
    {ps ps' : ProvSet} (h : ∀ q, ps q → ps' q) :
    ∀ q, setCtxProvs src ctx ps q → setCtxProvs src ctx ps' q := by
  intro q hq
  unfold setCtxProvs at hq ⊢
  obtain ⟨⟨r, hr⟩, hq⟩ := hq
  refine ⟨⟨r, h r hr⟩, ?_⟩
  rcases hq with hq | hq | ⟨rfl, hq⟩
  · exact Or.inl hq
  · exact Or.inr (Or.inl hq)
  · exact Or.inr (Or.inr ⟨rfl, h _ hq⟩)

theorem derivedProvs_mono {e : Entry} {ctx : CtxVal}
    {ps ps' : ProvSet} (h : ∀ q, ps q → ps' q) :
    ∀ q, derivedProvs e ctx ps q → derivedProvs e ctx ps' q := by
  intro q hq
  unfold derivedProvs at hq ⊢
  match he : e.effect with
  | .copiesSlot => simp only [he] at hq ⊢; exact h q hq
  | .dropsSlot => simp only [he] at hq ⊢; exact dropProvs_mono h q hq
  | .setsSlot false =>
    simp only [he] at hq ⊢; exact setCtxProvs_mono h q hq
  | .setsSlot true => simp only [he] at hq; cases hq
  | .emptySlot => simp only [he] at hq ⊢; exact hq
  | .fromGlobal => simp only [he] at hq ⊢; exact hq
  | .returnsStored => simp only [he] at hq ⊢; exact hq
  | .writes => simp only [he] at hq; cases hq
  | .logsDirectly => simp only [he] at hq; cases hq
  | .returnsSelf => simp only [he] at hq; cases hq
  | .returnsNil => simp only [he] at hq; cases hq
  | .updatesInPlace => simp only [he] at hq; cases hq
  | .unrelated => simp only [he] at hq; cases hq

/-- The provenance write of an in-place call is monotone, where the
receiver holds a token in the smaller state and what the strong
update replaces it with is monotone and within what was there joined
with what the weak write joins. -/
theorem provWrite_mono {p : Prog} {s s' : AState} {r : Nat}
    {F : ProvSet → ProvSet} {joined : ProvSet}
    (h : s.le s') (htok : ∃ t, s.vals r t)
    (hFmono : ∀ ps ps', (∀ q, ps q → ps' q) →
      ∀ q, F ps q → F ps' q)
    (hFsub : ∀ ps q, F ps q → ps q ∨ joined q) :
    ∀ o q,
      (if strongProvObject p r o ∧ ∀ t, s.vals r t ↔ t = .obj o then
        F (s.prov o) q
       else s.prov o q ∨
        ((s.vals r (.obj o) ∨ s.vals r .unknown ∨
            ∃ o', s.vals r (.obj o') ∧ mayAlias p o' o = true) ∧
          joined q)) →
      (if strongProvObject p r o ∧ ∀ t, s'.vals r t ↔ t = .obj o then
        F (s'.prov o) q
       else s'.prov o q ∨
        ((s'.vals r (.obj o) ∨ s'.vals r .unknown ∨
            ∃ o', s'.vals r (.obj o') ∧ mayAlias p o' o = true) ∧
          joined q)) := by
  intro o q hq
  by_cases hstrong' :
      strongProvObject p r o ∧ ∀ t, s'.vals r t ↔ t = .obj o
  · rw [if_pos hstrong']
    by_cases hstrong :
        strongProvObject p r o ∧ ∀ t, s.vals r t ↔ t = .obj o
    · rw [if_pos hstrong] at hq
      exact hFmono _ _ (h.2.2.1 o) q hq
    · exfalso
      apply hstrong
      refine ⟨hstrong'.1, fun t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
      · exact (hstrong'.2 t).1 (h.1 r t ht)
      · obtain ⟨t₀, ht₀⟩ := htok
        have : t₀ = .obj o := (hstrong'.2 t₀).1 (h.1 r t₀ ht₀)
        rw [ht, ← this]
        exact ht₀
  · rw [if_neg hstrong']
    by_cases hstrong :
        strongProvObject p r o ∧ ∀ t, s.vals r t ↔ t = .obj o
    · rw [if_pos hstrong] at hq
      rcases hFsub _ q hq with hq | hq
      · exact Or.inl (h.2.2.1 o q hq)
      · refine Or.inr ⟨Or.inl ?_, hq⟩
        exact h.1 r _ ((hstrong.2 (.obj o)).2 rfl)
    · rw [if_neg hstrong] at hq
      rcases hq with hq | ⟨hwritten, hjoined⟩
      · exact Or.inl (h.2.2.1 o q hq)
      · refine Or.inr ⟨?_, hjoined⟩
        rcases hwritten with hw | hw | ⟨o', hw, halias⟩
        · exact Or.inl (h.1 r _ hw)
        · exact Or.inr (Or.inl (h.1 r _ hw))
        · exact Or.inr (Or.inr ⟨o', h.1 r _ hw, halias⟩)


/-- What a strong `Ctx` update replaces provenance with is within what
was there joined with what the weak write joins: the source and
`fresh` are the weak write's, and `stored` was there. -/
theorem setCtxProvs_sub {src : Provenance} {ctx : CtxVal}
    {ps : ProvSet} {q : Provenance} :
    setCtxProvs src ctx ps q → ps q ∨ addCtxProvs src ctx q := by
  intro hq
  obtain ⟨-, hq | hq | ⟨rfl, hq⟩⟩ := hq
  · exact Or.inr (Or.inl hq)
  · exact Or.inr (Or.inr hq)
  · exact Or.inl hq

/-- The provenance write of `Event.Discard` is monotone where the
receiver holds a token in the smaller state: the strong update
replaces provenance with `disabled` alone, which the weak write joins
into every object the receiver may hold and their aliases. -/
theorem returnsNilWrite_mono {p : Prog} {s s' : AState} {r : Nat}
    (h : s.le s') (htok : ∃ t, s.vals r t) :
    ∀ o q,
      (if strongProvObject p r o ∧ (∀ t, s.vals r t ↔ t = .obj o) then
        q = .disabled ∧ (∃ t, s.vals r t)
       else s.prov o q ∨
        ((s.vals r (.obj o) ∨ s.vals r .unknown ∨
            ∃ o', s.vals r (.obj o') ∧ mayAlias p o' o = true) ∧
          q = .disabled)) →
      (if strongProvObject p r o ∧ (∀ t, s'.vals r t ↔ t = .obj o) then
        q = .disabled ∧ (∃ t, s'.vals r t)
       else s'.prov o q ∨
        ((s'.vals r (.obj o) ∨ s'.vals r .unknown ∨
            ∃ o', s'.vals r (.obj o') ∧ mayAlias p o' o = true) ∧
          q = .disabled)) := by
  intro o q hq
  by_cases hstrong' :
      strongProvObject p r o ∧ ∀ t, s'.vals r t ↔ t = .obj o
  · rw [if_pos hstrong']
    by_cases hstrong :
        strongProvObject p r o ∧ ∀ t, s.vals r t ↔ t = .obj o
    · rw [if_pos hstrong] at hq
      obtain ⟨t₀, ht₀⟩ := htok
      exact ⟨hq.1, t₀, h.1 r t₀ ht₀⟩
    · rw [if_neg hstrong] at hq
      rcases hq with hq | ⟨-, rfl⟩
      · -- Provenance already there, and the strong update in the
        -- larger state: the receiver holds the one object there, and
        -- a token in the smaller, so it holds that object alone in
        -- the smaller too, and the update was strong there.
        exfalso
        apply hstrong
        refine ⟨hstrong'.1, fun t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
        · exact (hstrong'.2 t).1 (h.1 r t ht)
        · obtain ⟨t₀, ht₀⟩ := htok
          have ht₀' : t₀ = .obj o := (hstrong'.2 t₀).1 (h.1 r t₀ ht₀)
          rw [ht, ← ht₀']
          exact ht₀
      · obtain ⟨t₀, ht₀⟩ := htok
        exact ⟨rfl, t₀, h.1 r t₀ ht₀⟩
  · rw [if_neg hstrong']
    by_cases hstrong :
        strongProvObject p r o ∧ ∀ t, s.vals r t ↔ t = .obj o
    · rw [if_pos hstrong] at hq
      refine Or.inr ⟨Or.inl ?_, hq.1⟩
      exact h.1 r _ ((hstrong.2 (.obj o)).2 rfl)
    · rw [if_neg hstrong] at hq
      rcases hq with hq | ⟨hwritten, hq⟩
      · exact Or.inl (h.2.2.1 o q hq)
      · refine Or.inr ⟨?_, hq⟩
        rcases hwritten with hw | hw | ⟨o', hw, halias⟩
        · exact Or.inl (h.1 r _ hw)
        · exact Or.inr (Or.inl (h.1 r _ hw))
        · exact Or.inr (Or.inr ⟨o', h.1 r _ hw, halias⟩)

/-- A call transfer is monotone where its receiver, when it has one,
holds a token in the smaller state. -/
theorem callTransfer_mono {p : Prog} {s s' : AState} {x : Nat}
    {e : Entry} {recv : Option Nat} {ctx : CtxVal} (h : s.le s')
    (htok : ∀ r, recv = some r → ∃ t, s.vals r t) :
    (callTransfer p s x e recv ctx).le
      (callTransfer p s' x e recv ctx) := by
  cases recv with
  | none =>
    cases hrecvTy : e.recv with
    | none =>
      unfold callTransfer
      simp only [hrecvTy]
      by_cases hmakes : makesObject e = true
      · simp only [hmakes, if_true]
        refine AState.setVal_mono (AState.joinProv_mono ?_
          (fun q hq => hq)) (fun t ht => ht)
        exact ⟨h.1, fun c t ht => ht.elim
          (fun ht => Or.inl (h.2.1 c t ht)) Or.inr,
          h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
      · simp only [hmakes, Bool.false_eq_true, if_false]
        by_cases hresult : e.result = .none
        · simp only [hresult, if_true]
          exact AState.setVal_mono h (fun t ht => ht)
        · simp only [hresult, if_false]
          exact AState.setVal_mono h (fun t ht => ht)
    | event =>
      unfold callTransfer
      simp only [hrecvTy]
      exact AState.setVal_mono (havoc_mono h) (fun t ht => ht)
    | logger =>
      unfold callTransfer
      simp only [hrecvTy]
      exact AState.setVal_mono (havoc_mono h) (fun t ht => ht)
    | context =>
      unfold callTransfer
      simp only [hrecvTy]
      exact AState.setVal_mono (havoc_mono h) (fun t ht => ht)
  | some r =>
    have htokr : ∃ t, s.vals r t := htok r rfl
    -- The object-making effects share their transfer.
    have hmakes :
        ((({ s with cells := fun c t => s.cells c t ∨
            (c.obj = .site x ∧ t = .nil) } : AState).joinProv
          (.site x) (fun q =>
          (∃ o, s.vals r (.obj o) ∧ derivedProvs e ctx (s.prov o) q) ∨
          (s.vals r .unknown ∧
            derivedProvs e ctx (ProvSet.single .unknown) q) ∨
          ((s.vals r .nil ∨ ∃ c, s.vals r (.addr c)) ∧
            e.result ≠ .event ∧ q = .unknown))).setVal x (fun t =>
          ((∃ o, s.vals r (.obj o)) ∨ s.vals r .unknown ∨
            ((s.vals r .nil ∨ ∃ c, s.vals r (.addr c)) ∧
              e.result ≠ .event)) ∧ t = .obj (.site x) ∨
          (s.vals r .nil ∧ e.result = .event ∧ t = .nil) ∨
          ((∃ c, s.vals r (.addr c)) ∧ t = .unknown))).le
        ((({ s' with cells := fun c t => s'.cells c t ∨
            (c.obj = .site x ∧ t = .nil) } : AState).joinProv
          (.site x) (fun q =>
          (∃ o, s'.vals r (.obj o) ∧ derivedProvs e ctx (s'.prov o) q) ∨
          (s'.vals r .unknown ∧
            derivedProvs e ctx (ProvSet.single .unknown) q) ∨
          ((s'.vals r .nil ∨ ∃ c, s'.vals r (.addr c)) ∧
            e.result ≠ .event ∧ q = .unknown))).setVal x (fun t =>
          ((∃ o, s'.vals r (.obj o)) ∨ s'.vals r .unknown ∨
            ((s'.vals r .nil ∨ ∃ c, s'.vals r (.addr c)) ∧
              e.result ≠ .event)) ∧ t = .obj (.site x) ∨
          (s'.vals r .nil ∧ e.result = .event ∧ t = .nil) ∨
          ((∃ c, s'.vals r (.addr c)) ∧ t = .unknown))) := by
      refine AState.setVal_mono (AState.joinProv_mono ?_ ?_) ?_
      · exact ⟨h.1, fun c t ht => ht.elim
          (fun ht => Or.inl (h.2.1 c t ht)) Or.inr,
          h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
      · intro q hq
        rcases hq with ⟨o, ho, hq⟩ | ⟨hu, hq⟩ | ⟨hnil, hresult, rfl⟩
        · exact Or.inl ⟨o, h.1 r _ ho,
            derivedProvs_mono (h.2.2.1 o) q hq⟩
        · exact Or.inr (Or.inl ⟨h.1 r _ hu, hq⟩)
        · refine Or.inr (Or.inr ⟨?_, hresult, rfl⟩)
          rcases hnil with hnil | ⟨c, hc⟩
          · exact Or.inl (h.1 r _ hnil)
          · exact Or.inr ⟨c, h.1 r _ hc⟩
      · intro t ht
        rcases ht with ⟨ht, rfl⟩ | ⟨hnil, hresult, rfl⟩ | ⟨⟨c, hc⟩, rfl⟩
        · refine Or.inl ⟨?_, rfl⟩
          rcases ht with ⟨o, ho⟩ | hu | ⟨hnil, hresult⟩
          · exact Or.inl ⟨o, h.1 r _ ho⟩
          · exact Or.inr (Or.inl (h.1 r _ hu))
          · refine Or.inr (Or.inr ⟨?_, hresult⟩)
            rcases hnil with hnil | ⟨c, hc⟩
            · exact Or.inl (h.1 r _ hnil)
            · exact Or.inr ⟨c, h.1 r _ hc⟩
        · exact Or.inr (Or.inl ⟨h.1 r _ hnil, hresult, rfl⟩)
        · exact Or.inr (Or.inr ⟨⟨c, h.1 r _ hc⟩, rfl⟩)
    cases heffect : e.effect with
    | writes =>
      unfold callTransfer
      simp only [heffect]
      exact AState.setVal_mono h (fun t ht => ht)
    | logsDirectly =>
      unfold callTransfer
      simp only [heffect]
      exact AState.setVal_mono h (fun t ht => ht)
    | returnsSelf =>
      unfold callTransfer
      simp only [heffect]
      exact AState.setVal_mono h (h.1 r)
    | copiesSlot =>
      unfold callTransfer
      simp only [heffect]
      exact hmakes
    | setsSlot b =>
      cases b with
      | true =>
        unfold callTransfer
        simp only [heffect]
        refine AState.setVal_mono ?_ (h.1 r)
        refine ⟨h.1, h.2.1, ?_, h.2.2.2.1, h.2.2.2.2⟩
        exact provWrite_mono h htokr
          (fun ps ps' hps => setCtxProvs_mono hps)
          (fun ps q hq => setCtxProvs_sub hq)
      | false =>
        unfold callTransfer
        simp only [heffect]
        exact hmakes
    | dropsSlot =>
      unfold callTransfer
      simp only [heffect]
      exact hmakes
    | returnsStored =>
      unfold callTransfer
      simp only [heffect]
      exact hmakes
    | emptySlot =>
      unfold callTransfer
      simp only [heffect]
      exact hmakes
    | fromGlobal =>
      unfold callTransfer
      simp only [heffect]
      exact hmakes
    | returnsNil =>
      unfold callTransfer
      simp only [heffect]
      refine AState.setVal_mono ?_
        (fun t ht => ⟨⟨ht.1.choose, h.1 r _ ht.1.choose_spec⟩, ht.2⟩)
      refine ⟨h.1, h.2.1, ?_, h.2.2.2.1, h.2.2.2.2⟩
      exact returnsNilWrite_mono h htokr
    | updatesInPlace =>
      unfold callTransfer
      simp only [heffect]
      refine AState.setVal_mono ?_ (fun t ht => ht)
      refine ⟨h.1, h.2.1, ?_, h.2.2.2.1, h.2.2.2.2⟩
      intro o q hq
      rcases hq with hq | ⟨hwritten, rfl⟩
      · exact Or.inl (h.2.2.1 o q hq)
      · refine Or.inr ⟨?_, rfl⟩
        rcases hwritten with hw | hw | ⟨o', hw, halias⟩
        · exact Or.inl (h.1 r _ hw)
        · exact Or.inr (Or.inl (h.1 r _ hw))
        · exact Or.inr (Or.inr ⟨o', h.1 r _ hw, halias⟩)
    | unrelated =>
      unfold callTransfer
      simp only [heffect]
      by_cases hresult : e.result = .none
      · simp only [hresult, if_true]
        exact AState.setVal_mono h (fun t ht => ht)
      · simp only [hresult, if_false]
        exact AState.setVal_mono h
          (fun t ht => ⟨⟨ht.1.choose, h.1 r _ ht.1.choose_spec⟩, ht.2⟩)

/-- A transfer is monotone from a closed state where a call's
receiver holds a token there. -/
theorem transfer_mono {p : Prog} {s s' : AState} {x : Nat}
    (hs : Closed p s) (h : s.le s')
    (htok : ∀ ei r fresh, p.ops[x]? = some (.call ei (some r) fresh) →
      ∃ t, s.vals r t) :
    (transfer p s x).le (transfer p s' x) := by
  -- The forms that only define their id share their transfer.
  have hdefs : ({ s with defs := fun y => s.defs y ∨ y = x } : AState).le
      ({ s' with defs := fun y => s'.defs y ∨ y = x } : AState) := by
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
    intro y hy
    rcases hy with hy | rfl
    · exact Or.inl (h.2.2.2.2 y hy)
    · exact Or.inr rfl
  cases hop : p.ops[x]? with
  | none =>
    unfold transfer
    simp only [hop]
    exact h
  | some op =>
    cases op with
    | unknown =>
      unfold transfer
      simp only [hop]
      exact AState.setCtx_mono
        (AState.setVal_mono (havoc_mono h) (fun t ht => ht))
        (fun k hk => hk)
    | nilConst =>
      unfold transfer
      simp only [hop]
      exact AState.setVal_mono h (fun t ht => ht)
    | call ei recv fresh =>
      unfold transfer
      simp only [hop]
      cases hcat : catalog[ei]? with
      | some e =>
        simp only [hcat]
        exact callTransfer_mono h
          (fun r hr => htok ei r fresh (by rw [hop, hr]))
      | none =>
        simp only [hcat]
        exact AState.setVal_mono (havoc_mono h) (fun t ht => ht)
    | phi edges =>
      unfold transfer
      simp only [hop]
      exact hdefs
    | litParam args =>
      unfold transfer
      simp only [hop]
      exact hdefs
    | litCall param arg =>
      unfold transfer
      simp only [hop]
      refine ⟨?_, h.2.1, h.2.2.1, ?_, ?_⟩
      · intro y t ht
        by_cases hy : y = param
        · simp only [hy, if_true] at ht ⊢
          exact h.1 arg t ht
        · simp only [hy, if_false] at ht ⊢
          exact (AState.setVal_mono h (h.1 arg)).1 y t ht
      · intro y k hk
        by_cases hy : y = param
        · simp only [hy, if_true] at hk ⊢
          exact h.2.2.2.1 arg k hk
        · simp only [hy, if_false] at hk ⊢
          exact h.2.2.2.1 y k hk
      · intro y hy
        rcases hy with hy | rfl | rfl
        · exact Or.inl (h.2.2.2.2 y hy)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
    | root known =>
      cases known with
      | true =>
        unfold transfer
        simp only [hop]
        refine AState.setVal_mono ⟨h.1, ?_, h.2.2.1, h.2.2.2.1,
          h.2.2.2.2⟩ (fun t ht => ht)
        intro c t hc
        rcases hc with hc | hc
        · exact Or.inl (h.2.1 c t hc)
        · exact Or.inr hc
      | false =>
        unfold transfer
        simp only [hop]
        exact hdefs
    | fieldAddr base k =>
      unfold transfer
      simp only [hop]
      exact hdefs
    | indexAddr base ix =>
      unfold transfer
      simp only [hop]
      exact hdefs
    | store a v =>
      unfold transfer
      simp only [hop]
      have hstore := storeTokens_mono (a := a) hs h (h.1 v)
      refine ⟨hstore.1, hstore.2.1, hstore.2.2.1, hstore.2.2.2.1, ?_⟩
      intro y hy
      rcases hy with hy | rfl
      · exact Or.inl (h.2.2.2.2 y hy)
      · exact Or.inr rfl
    | load a =>
      unfold transfer
      simp only [hop]
      exact AState.setCtx_mono
        (AState.setVal_mono h (loadTokens_mono h (h.1 a)))
        (fun k hk => hk)
    | mkClosure entry =>
      unfold transfer
      simp only [hop]
      exact AState.setVal_mono h (fun t ht => ht)
    | callFn entry =>
      unfold transfer
      simp only [hop]
      exact hdefs
    | deferFn entry =>
      unfold transfer
      simp only [hop]
      exact hdefs

/-- The values an edge into a block carries are monotone: a Phi holds
its edge's value, or nothing, in both states. -/
theorem enterVals_mono {α : Type} {phis : List Nat}
    {edgeOf : Nat → Option Nat}
    {g g' base base' : Nat → α → Prop} (hg : ∀ c t, g c t → g' c t)
    (hb : ∀ y t, base y t → base' y t) :
    ∀ y t, (if y ∈ phis then
        (match edgeOf y with | some c => g c t | none => False)
        else base y t) →
      (if y ∈ phis then
        (match edgeOf y with | some c => g' c t | none => False)
        else base' y t) := by
  intro y t ht
  by_cases hy : y ∈ phis
  · rw [if_pos hy] at ht ⊢
    cases hedge : edgeOf y with
    | some c =>
      simp only [hedge] at ht ⊢
      exact hg c t ht
    | none =>
      simp only [hedge] at ht
  · rw [if_neg hy] at ht ⊢
    exact hb y t ht

/-- Entering a block is monotone. -/
theorem enterBlock_mono {p : Prog} {q b : Nat} {s s' : AState}
    (h : s.le s') : (enterBlock p q b s).le (enterBlock p q b s') := by
  cases hblk : p.blocks[b]? with
  | none =>
    unfold enterBlock
    simp only [hblk]
    exact AState.le_refl _
  | some blk =>
    unfold enterBlock
    simp only [hblk]
    refine ⟨?_, h.2.1, h.2.2.1, ?_, ?_⟩
    · exact enterVals_mono (fun c t ht => h.1 c t ht) h.1
    · exact enterVals_mono (fun c k hk => h.2.2.2.1 c k hk) h.2.2.2.1
    · intro y hy
      simp only [] at hy ⊢
      exact enterVals_mono (phis := blk.phis)
        (edgeOf := fun φ => match p.ops[φ]? with
          | some (.phi edges) => edges[blk.preds.idxOf q]?
          | _ => none)
        (g := fun c _ => s.defs c) (g' := fun c _ => s'.defs c)
        (base := fun y _ => s.defs y) (base' := fun y _ => s'.defs y)
        (fun c _ hc => h.2.2.2.2 c hc)
        (fun y _ hy => h.2.2.2.2 y hy) y () hy

/-- The join of a list of states is monotone in the states. -/
theorem AState.joinList_mono {X X' : Point → AState}
    (hX : ∀ pt, (X pt).le (X' pt)) {pts : List Point} :
    (joinList (pts.map X)).le (joinList (pts.map X')) :=
  joinList_le fun a ha => by
    obtain ⟨pt, hpt, rfl⟩ := List.mem_map.mp ha
    exact le_trans (hX pt)
      (le_joinList_of_mem (List.mem_map.mpr ⟨pt, hpt, rfl⟩))

/-- The join of block exits is monotone in the states. -/
theorem exitsJoin_mono {p : Prog} {X X' : Point → AState}
    (hX : ∀ pt, (X pt).le (X' pt)) (bs : List Nat) :
    (exitsJoin p X bs).le (exitsJoin p X' bs) := by
  unfold exitsJoin
  exact AState.joinList_le fun a ha => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact AState.le_trans (hX _)
      (AState.le_joinList_of_mem (List.mem_map.mpr ⟨b, hb, rfl⟩))

/-- A closure body's entry state is monotone in the states. -/
theorem closureEntryState_mono {p : Prog} {X X' : Point → AState}
    (hX : ∀ pt, (X pt).le (X' pt)) (e : Nat) :
    (closureEntryState p X e).le (closureEntryState p X' e) := by
  unfold closureEntryState
  refine AState.join_mono (AState.join_mono ?_ ?_) ?_
  · exact AState.joinList_mono hX
  · by_cases hempty :
        (pointsOf p fun op => op == .deferFn e).isEmpty
    · simp only [hempty, if_true]
      exact AState.le_refl _
    · simp only [hempty, Bool.false_eq_true, if_false]
      exact AState.join_mono (exitsJoin_mono hX _) (exitsJoin_mono hX _)
  · by_cases hesc : p.escaping e
    · simp only [hesc, if_true]
      exact AState.joinList_mono hX
    · simp only [hesc, Bool.false_eq_true, if_false]
      exact AState.le_refl _

/-- The escaping bodies' writes are monotone in the states. -/
theorem escapingWrites_mono {p : Prog} {X X' : Point → AState}
    (hX : ∀ pt, (X pt).le (X' pt)) :
    (escapingWrites p X).le (escapingWrites p X') := by
  unfold escapingWrites
  exact exitsJoin_mono hX _

/-! ## The concretization relation

A concrete identity is related to the abstract objects that may be
it: a relation, not a function, because two pointer parameters that
hold one instance are two unknown objects, and a value of unknown
origin may be an object a known site made. The relation is extended
at an allocation, where the identity is unused, by replacing what it
was related to; nothing mentioned is related to the old object then.

The relation between a run state and an abstract state is in parts,
because a frame's return takes its values from the call and its heap
and cells from the body: what each defined value may hold, what each
mentioned cell may hold, and the provenance of each mentioned object.
A cell or object no value, cell, frame or deferred body mentions is
not spoken of: an unseen call may change it, and nothing reads it
until a value mentions it again, which is a transfer that joins
`unknown` or the value's own token.

The provenance part is stated with the prices the transfers ask. A
disabled object needs no provenance: it logs nothing whatever its
slot holds, and a strong `Ctx` update drops `disabled` from the
abstract state while the concrete object keeps it. An object whose
abstract provenance joins `unknown` needs none either: an unseen call
may have left it in any state. And `stored` may be concrete where the
abstract state does not hold it: a `Ctx` call that returns a copy
keeps the receiver's `stored`, which an `unknown` receiver may have
had without the abstract state saying so. None of the three can make
a silent terminator log without the context: must-context excludes
`unknown`, and a `stored` context is a context. -/

/-- The provenances a concrete context state is: its sources, `fresh`
when its slot is fresh, `disabled` alone when it is disabled with no
source and no fresh context, and `none` alone when it has none of
those. Never empty. -/
def concProvs (pr : CProv) : ProvSet := fun q =>
  (q = .event ∧ pr.src.event = true) ∨
  (q = .context ∧ pr.src.context = true) ∨
  (q = .stored ∧ pr.src.stored = true) ∨
  (q = .fresh ∧ pr.fresh = true) ∨
  (q = .disabled ∧ pr.disabled = true ∧ pr.src = Sources.empty ∧
    pr.fresh = false) ∨
  (q = .none ∧ pr.src = Sources.empty ∧ pr.fresh = false ∧
    pr.disabled = false)

/-- A concrete context state has a provenance. -/
theorem concProvs_nonempty (pr : CProv) : ∃ q, concProvs pr q := by
  by_cases he : pr.src.event = true
  · exact ⟨.event, Or.inl ⟨rfl, he⟩⟩
  by_cases hc : pr.src.context = true
  · exact ⟨.context, Or.inr (Or.inl ⟨rfl, hc⟩)⟩
  by_cases hs : pr.src.stored = true
  · exact ⟨.stored, Or.inr (Or.inr (Or.inl ⟨rfl, hs⟩))⟩
  have hsrc : pr.src = Sources.empty := by
    cases hsrc : pr.src with
    | mk e c st =>
      simp only [hsrc, Sources.empty, Bool.not_eq_true] at he hc hs ⊢
      rw [he, hc, hs]
  by_cases hf : pr.fresh = true
  · exact ⟨.fresh, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hf⟩)))⟩
  by_cases hd : pr.disabled = true
  · exact ⟨.disabled, Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨rfl, hd, hsrc, by simp [hf]⟩))))⟩
  · exact ⟨.none, Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr ⟨rfl, hsrc, by simp [hf], by simp [hd]⟩))))⟩

/-- A concrete path and an abstract path name one cell: fields are
fields, a constant element is that element, an element at a parameter
index is the element that index has in the run, and a summary element
is any element. -/
inductive PathCorr (iv : Nat → Nat) : List CSel → List Sel → Prop where
  | nil : PathCorr iv [] []
  | fld {k : Nat} {path : List CSel} {path' : List Sel} :
      PathCorr iv path path' → PathCorr iv (.f k :: path) (.fld k :: path')
  | elemConst {k : Nat} {path : List CSel} {path' : List Sel} :
      PathCorr iv path path' →
      PathCorr iv (.e k :: path) (.elem (.const k) :: path')
  | elemOnce {j : Nat} {path : List CSel} {path' : List Sel} :
      PathCorr iv path path' →
      PathCorr iv (.e (iv j) :: path) (.elem (.once j) :: path')
  | elemMany {k : Nat} {path : List CSel} {path' : List Sel} :
      PathCorr iv path path' →
      PathCorr iv (.e k :: path) (.elem .many :: path')

/-- A concrete value may hold a token: nil is nil, an object is an
abstract object it is related to, an address is the address of a cell
of a related object at a corresponding path, a closure is the object
of a `mkClosure` of its entry, and any value may hold the unknown
token, which is what a value the analysis cannot see holds. A context
value holds no token but the unknown one: freshness through a value
is the `fresh` flag of the call, not a token. -/
def ValToken (p : Prog) (R : Nat → AObj → Prop) (iv : Nat → Nat) :
    CVal → Token → Prop
  | .nil, .nil => True
  | .obj o, .obj a => R o a
  | .addr inst path, .addr c => R inst c.obj ∧ PathCorr iv path c.path
  | .closure e _ _, .obj (.site x) => p.ops[x]? = some (.mkClosure e)
  | _, .unknown => True
  | _, _ => False

/-- An identity is mentioned by a run: a defined value, a written
cell, a frame or a deferred body holds a value that mentions it. -/
def Mentioned (s : CState) (o : Nat) : Prop :=
  (∃ v, s.defs v ∧ Mentions o (s.env v)) ∨
  (∃ c v, s.cells c = some v ∧ Mentions o v) ∨
  (∃ f ∈ s.frames, ∃ v, f.defs v ∧ Mentions o (f.env v)) ∨
  (∃ d ∈ s.defers, ∃ v, d.2.2 v ∧ Mentions o (d.2.1 v))

/-- The concretization relation, in parts: values, cells and
provenances. The context values and the definedness of the abstract
state are not spoken of here beyond definedness, which the havoc of
an unseen call reads. -/
def Alpha (p : Prog) (R : Nat → AObj → Prop) (s : CState)
    (a : AState) : Prop :=
  (∀ v, s.defs v → ∃ t, ValToken p R s.iv (s.env v) t ∧ a.vals v t) ∧
  (∀ v, s.defs v → a.defs v) ∧
  (∀ inst path o path', R inst o → PathCorr s.iv path path' →
    Mentioned s inst →
    (∀ v, s.cells (inst, path) = some v →
      ∃ t, ValToken p R s.iv v t ∧ a.cells ⟨o, path'⟩ t) ∧
    (s.cells (inst, path) = none →
      a.cells ⟨o, path'⟩ .nil ∨ a.cells ⟨o, path'⟩ .unknown)) ∧
  (∀ o aobj, R o aobj → Mentioned s o →
    (∃ q, a.prov aobj q) ∧
    (∀ pr, s.heap o = some pr → pr.disabled = true ∨
      a.prov aobj .unknown ∨
      ∀ q, concProvs pr q → a.prov aobj q ∨ q = .stored) ∧
    (s.heap o = none → a.prov aobj .unknown))

/-- The relation is monotone in the abstract state. -/
theorem Alpha.mono {p : Prog} {R : Nat → AObj → Prop} {s : CState}
    {a a' : AState} (h : Alpha p R s a) (hle : a.le a') :
    Alpha p R s a' :=
  ⟨fun v hv => by
     obtain ⟨t, ht, ha⟩ := h.1 v hv
     exact ⟨t, ht, hle.1 v t ha⟩,
   fun v hv => hle.2.2.2.2 v (h.2.1 v hv),
   fun inst path o path' hR hpath hm =>
     ⟨fun v hv => by
        obtain ⟨t, ht, ha⟩ := (h.2.2.1 inst path o path' hR hpath hm).1 v hv
        exact ⟨t, ht, hle.2.1 _ t ha⟩,
      fun hv => ((h.2.2.1 inst path o path' hR hpath hm).2 hv).elim
        (fun ha => Or.inl (hle.2.1 _ _ ha))
        (fun ha => Or.inr (hle.2.1 _ _ ha))⟩,
   fun o aobj hR hm =>
     ⟨by obtain ⟨q, hq⟩ := (h.2.2.2 o aobj hR hm).1
         exact ⟨q, hle.2.2.1 aobj q hq⟩,
      fun pr hpr =>
        ((h.2.2.2 o aobj hR hm).2.1 pr hpr).elim Or.inl
          (fun hq => hq.elim
            (fun hu => Or.inr (Or.inl (hle.2.2.1 aobj _ hu)))
            (fun hsub => Or.inr (Or.inr fun q hq =>
              (hsub q hq).elim
                (fun ha => Or.inl (hle.2.2.1 aobj q ha)) Or.inr))),
      fun hnone =>
        hle.2.2.1 aobj _ ((h.2.2.2 o aobj hR hm).2.2 hnone)⟩⟩

/-- The relation at a join of abstract states. -/
theorem Alpha.join_left {p : Prog} {R : Nat → AObj → Prop}
    {s : CState} {a b : AState} (h : Alpha p R s a) :
    Alpha p R s (a.join b) :=
  h.mono (AState.le_join_left a b)

theorem Alpha.join_right {p : Prog} {R : Nat → AObj → Prop}
    {s : CState} {a b : AState} (h : Alpha p R s b) :
    Alpha p R s (a.join b) :=
  h.mono (AState.le_join_right a b)

/-- The relation with its values and definedness from one abstract
state and its cells and provenances from another, as a frame's return
takes them. -/
theorem Alpha.combine {p : Prog} {R : Nat → AObj → Prop} {s : CState}
    {a b : AState} (ha : Alpha p R s a) (hb : Alpha p R s b) :
    Alpha p R s { b with vals := a.vals, defs := a.defs } :=
  ⟨ha.1, ha.2.1, hb.2.2.1, hb.2.2.2⟩

/-- A silent terminator logs fine, where the relation holds: the
receiver's token is nil, or an object that must have context or is
`disabled` alone, and the provenance part of the relation says the
concrete object is disabled or carries a source. -/
theorem Alpha.loggedFine {p : Prog} {R : Nat → AObj → Prop}
    {s : CState} {a : AState} {r : Nat} (h : Alpha p R s a)
    (hr : s.defs r) (hsilent : Silent a r)
    (hrecv : s.env r = .nil ∨ ∃ o, s.env r = .obj o) :
    LoggedFine s r := by
  obtain ⟨t, ht, ha⟩ := h.1 r hr
  have htok := hsilent t ha
  cases henv : s.env r with
  | nil => exact Or.inl henv
  | obj o =>
    rw [henv] at ht
    cases t with
    | nil => cases ht
    | addr c => cases ht
    | unknown => cases htok
    | obj aobj =>
      -- `ht` is the relation of the object to its abstract object.
      have hm : Mentioned s o :=
        Or.inl ⟨r, hr, by rw [henv]; exact Mentions.obj⟩
      obtain ⟨-, hprov, hnone⟩ := h.2.2.2 o aobj ht hm
      cases hheap : s.heap o with
      | none =>
        have hu := hnone hheap
        cases htok with
        | inl hmust => exact absurd hu hmust.2.2.2.2
        | inr hdis => exact absurd hu hdis.2.2.2.2.2.2
      | some pr =>
        refine Or.inr ⟨o, pr, henv, hheap, ?_⟩
        rcases hprov pr hheap with hd | hu | hsub
        · exact Or.inl hd
        · cases htok with
          | inl hmust => exact absurd hu hmust.2.2.2.2
          | inr hdis => exact absurd hu hdis.2.2.2.2.2.2
        · -- Every concrete provenance is in the abstract state or is
          -- `stored`; a must-context state and a `disabled`-alone
          -- state each leave the concrete object disabled or carrying
          -- a source.
          by_cases hd : pr.disabled = true
          · exact Or.inl hd
          right
          obtain ⟨q, hq⟩ := concProvs_nonempty pr
          rcases hsub q hq with hqa | rfl
          · cases htok with
            | inl hmust =>
              -- `q` is in a must-context state, so it is a source.
              rcases hq with ⟨rfl, hsrc⟩ | ⟨rfl, hsrc⟩ | ⟨rfl, hsrc⟩ |
                ⟨rfl, -⟩ | ⟨rfl, hd', -⟩ | ⟨rfl, -⟩
              · simp [Sources.meets, Sources.inter, Sources.all,
                  Sources.empty, hsrc]
              · simp [Sources.meets, Sources.inter, Sources.all,
                  Sources.empty, hsrc]
              · simp [Sources.meets, Sources.inter, Sources.all,
                  Sources.empty, hsrc]
              · exact absurd hqa hmust.2.2.1
              · exact (hd hd').elim
              · exact absurd hqa hmust.2.1
            | inr hdis =>
              rcases hq with ⟨rfl, hsrc⟩ | ⟨rfl, hsrc⟩ | ⟨rfl, hsrc⟩ |
                ⟨rfl, -⟩ | ⟨rfl, hd', -⟩ | ⟨rfl, -⟩
              · exact absurd hqa hdis.2.2.1
              · exact absurd hqa hdis.2.2.2.1
              · exact absurd hqa hdis.2.2.2.2.1
              · exact absurd hqa hdis.2.2.2.2.2.1
              · exact (hd hd').elim
              · exact absurd hqa hdis.2.1
          · -- `q` is `stored`, which is a source.
            have hsrc : pr.src.stored = true := by
              rcases hq with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, hsrc⟩ | ⟨h, -⟩ |
                ⟨h, -⟩ | ⟨h, -⟩
              · cases h
              · cases h
              · exact hsrc
              · cases h
              · cases h
              · cases h
            simp [Sources.meets, Sources.inter, Sources.all,
              Sources.empty, hsrc]
  | addr inst path =>
    rw [henv] at ht
    cases t with
    | nil => cases ht
    | obj aobj => cases ht
    | addr c => cases htok
    | unknown => cases htok
  | ctx fresh =>
    rw [henv] at ht
    cases t with
    | nil => cases ht
    | obj aobj => cases ht
    | addr c => cases ht
    | unknown => cases htok
  | closure e env defs =>
    -- A terminator's receiver is an event or a Logger, not a closure:
    -- that is the type discipline `Prog.wf` and preservation keep,
    -- stated here as the hypothesis it is.
    rcases hrecv with hrecv' | ⟨o, hrecv'⟩ <;> simp [henv] at hrecv'

/-- The initial state is below the least fixpoint at the entry. -/
theorem initial_le_abstractStates (p : Prog) :
    initialState.le (abstractStates p (0, 0)) :=
  component_le_abstractStates (comp := fun _ => initialState)
    (fun X _ => AState.le_refl _) (fun X => initial_le_flow p X)

/-- The relation at the entry of a run: a pointer parameter's instance
is its unknown object, and nothing else is related. Two parameters
that hold one instance are both related to it. -/
def initialRel (p : Prog) (s : CState) : Nat → AObj → Prop :=
  fun inst a => ∃ r, p.ops[r]? = some (.root false) ∧
    s.env r = .addr inst [] ∧ a = .unknown r (.other 0)

/-- The relation holds at the entry of a run, in the least fixpoint
state there: a parameter holds the address of its unknown object,
whose cells hold the unknown token and whose provenance is `unknown`,
as `initialState` has it. -/
theorem Alpha.initial {p : Prog} {s : CState} (hs : CInitial p s) :
    Alpha p (initialRel p s) s (abstractStates p (0, 0)) := by
  have hclosed := closed_abstractStates p (0, 0)
  have hinitial := initial_le_abstractStates p
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv
    have hop : p.ops[v]? = some (.root false) := hs.2.2.2.2.2.2 v hv
    obtain ⟨-, inst, henv⟩ := hs.2.2.2.2.2.1 v hop
    refine ⟨.addr ⟨.unknown v (.other 0), []⟩, ?_, ?_⟩
    · rw [henv]
      exact ⟨⟨v, hop, henv, rfl⟩, PathCorr.nil⟩
    apply hclosed.1
    show derivedVals p (abstractStates p (0, 0)) v _
    unfold derivedVals
    simp only [hop]
  · intro v hv
    have hop : p.ops[v]? = some (.root false) := hs.2.2.2.2.2.2 v hv
    apply hclosed.2.2.2.2
    show derivedDefs p (abstractStates p (0, 0)) v
    unfold derivedDefs
    simp only [hop]
  · intro inst path o path' hR _ _
    obtain ⟨r, -, -, rfl⟩ := hR
    have hcell : (abstractStates p (0, 0)).cells
        ⟨.unknown r (.other 0), path'⟩ .unknown :=
      hinitial.2.1 _ _ ⟨rfl, rfl⟩
    exact ⟨fun v _ => ⟨.unknown, by cases v <;> trivial, hcell⟩,
      fun _ => Or.inr hcell⟩
  · intro o aobj hR _
    obtain ⟨r, -, -, rfl⟩ := hR
    have hprov : (abstractStates p (0, 0)).prov
        (.unknown r (.other 0)) .unknown :=
      hinitial.2.2.1 _ _ (Or.inl ⟨rfl, rfl⟩)
    exact ⟨⟨.unknown, hprov⟩,
      fun _ _ => Or.inr (Or.inl hprov), fun _ => hprov⟩

/-! ## Token discipline of the least fixpoint

The tokens an id may hold are disciplined by its form: a root holds
its own address alone, a `mkClosure` its own object, an `unknown`
the unknown token, a `nilConst` nil. Each is a crafted pre-fixpoint:
the state that allows only those tokens for such ids and everything
else, which one round of the flow equations does not grow. -/

/-- The abstract object of a root: its site for a variable the
function makes, its unknown object for a pointer parameter. -/
def rootObj (r : Nat) (known : Bool) : AObj :=
  if known then .site r else .unknown r (.other 0)

/-- The tokens an id of each form may hold, where the form decides. -/
def TokenKind (p : Prog) (y : Nat) (t : Token) : Prop :=
  match p.ops[y]? with
  | some (.root known) => t = .addr ⟨rootObj y known, []⟩
  | some (.mkClosure _) => t = .obj (.site y)
  | some .unknown => t = .unknown
  | some .nilConst => t = .nil
  | _ => True

theorem wf_phi_op {p : Prog} (hwf : p.wf = true) {b y : Nat}
    (hy : y ∈ phisOf p b) : ∃ edges, p.ops[y]? = some (.phi edges) := by
  have hc := Prog.wf_core hwf
  unfold Prog.wfCore at hc
  simp only [Bool.and_eq_true] at hc
  unfold phisOf at hy
  cases hb : p.blocks[b]? with
  | none => simp [hb] at hy
  | some blk =>
    simp only [hb, Option.map_some, Option.getD_some] at hy
    have hblk := (List.all_eq_true.1 hc.1.2) blk (List.mem_of_getElem? hb)
    simp only [Bool.and_eq_true] at hblk
    have hphi := (List.all_eq_true.1 hblk.1.2) y hy
    cases hop : p.ops[y]? with
    | none => simp [hop] at hphi
    | some op =>
      cases op <;> simp [hop] at hphi
      exact ⟨_, rfl⟩

theorem joinList_vals_mem {l : List AState} {y : Nat} {t : Token}
    (h : (AState.joinList l).vals y t) : ∃ s ∈ l, s.vals y t := by
  have key : ∀ (l : List AState) (acc : AState),
      (l.foldl AState.join acc).vals y t →
      acc.vals y t ∨ ∃ s ∈ l, s.vals y t := by
    intro l
    induction l with
    | nil => intro acc h; exact Or.inl h
    | cons a l ih =>
      intro acc h
      simp only [List.foldl_cons] at h
      rcases ih _ h with h | ⟨s, hs, hst⟩
      · rcases h with h | h
        · exact Or.inl h
        · exact Or.inr ⟨a, by simp, h⟩
      · exact Or.inr ⟨s, List.mem_cons_of_mem a hs, hst⟩
  unfold AState.joinList at h
  rcases key l AState.bot h with h | h
  · cases h
  · exact h

theorem joinList_cells_mem {l : List AState} {c : ACell} {t : Token}
    (h : (AState.joinList l).cells c t) : ∃ s ∈ l, s.cells c t := by
  have key : ∀ (l : List AState) (acc : AState),
      (l.foldl AState.join acc).cells c t →
      acc.cells c t ∨ ∃ s ∈ l, s.cells c t := by
    intro l
    induction l with
    | nil => intro acc h; exact Or.inl h
    | cons a l ih =>
      intro acc h
      simp only [List.foldl_cons] at h
      rcases ih _ h with h | ⟨s, hs, hst⟩
      · rcases h with h | h
        · exact Or.inl h
        · exact Or.inr ⟨a, by simp, h⟩
      · exact Or.inr ⟨s, List.mem_cons_of_mem a hs, hst⟩
  unfold AState.joinList at h
  rcases key l AState.bot h with h | h
  · cases h
  · exact h

theorem joinList_prov_mem {l : List AState} {o : AObj} {q : Provenance}
    (h : (AState.joinList l).prov o q) : ∃ s ∈ l, s.prov o q := by
  have key : ∀ (l : List AState) (acc : AState),
      (l.foldl AState.join acc).prov o q →
      acc.prov o q ∨ ∃ s ∈ l, s.prov o q := by
    intro l
    induction l with
    | nil => intro acc h; exact Or.inl h
    | cons a l ih =>
      intro acc h
      simp only [List.foldl_cons] at h
      rcases ih _ h with h | ⟨s, hs, hst⟩
      · rcases h with h | h
        · exact Or.inl h
        · exact Or.inr ⟨a, by simp, h⟩
      · exact Or.inr ⟨s, List.mem_cons_of_mem a hs, hst⟩
  unfold AState.joinList at h
  rcases key l AState.bot h with h | h
  · cases h
  · exact h

theorem joinList_defs_mem {l : List AState} {y : Nat}
    (h : (AState.joinList l).defs y) : ∃ s ∈ l, s.defs y := by
  have key : ∀ (l : List AState) (acc : AState),
      (l.foldl AState.join acc).defs y →
      acc.defs y ∨ ∃ s ∈ l, s.defs y := by
    intro l
    induction l with
    | nil => intro acc h; exact Or.inl h
    | cons a l ih =>
      intro acc h
      simp only [List.foldl_cons] at h
      rcases ih _ h with h | ⟨s, hs, hst⟩
      · rcases h with h | h
        · exact Or.inl h
        · exact Or.inr ⟨a, by simp, h⟩
      · exact Or.inr ⟨s, List.mem_cons_of_mem a hs, hst⟩
  unfold AState.joinList at h
  rcases key l AState.bot h with h | h
  · cases h
  · exact h

theorem exitsJoin_vals_mem {p : Prog} {X : Point → AState}
    {bs : List Nat} {y : Nat} {t : Token}
    (h : (exitsJoin p X bs).vals y t) :
    ∃ b ∈ bs, (X (exitPoint p b)).vals y t := by
  unfold exitsJoin at h
  obtain ⟨s, hs, hst⟩ := joinList_vals_mem h
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hs
  exact ⟨b, hb, hst⟩

theorem closureEntryState_vals_mem {p : Prog} {X : Point → AState}
    {e y : Nat} {t : Token} (h : (closureEntryState p X e).vals y t) :
    ∃ pt, (X pt).vals y t := by
  unfold closureEntryState at h
  rcases h with h | h
  · rcases h with h | h
    · obtain ⟨s, hs, hst⟩ := joinList_vals_mem h
      obtain ⟨pt, -, rfl⟩ := List.mem_map.mp hs
      exact ⟨pt, hst⟩
    · by_cases hempty :
          (pointsOf p fun op => op == .deferFn e).isEmpty
      · simp only [hempty, if_true] at h
        cases h
      · simp only [hempty, Bool.false_eq_true, if_false] at h
        rcases h with h | h
        · obtain ⟨b, -, hb⟩ := exitsJoin_vals_mem h
          exact ⟨exitPoint p b, hb⟩
        · obtain ⟨b, -, hb⟩ := exitsJoin_vals_mem h
          exact ⟨exitPoint p b, hb⟩
  · by_cases hesc : p.escaping e
    · simp only [hesc, if_true] at h
      obtain ⟨s, hs, hst⟩ := joinList_vals_mem h
      obtain ⟨pt, -, rfl⟩ := List.mem_map.mp hs
      exact ⟨pt, hst⟩
    · simp only [hesc, Bool.false_eq_true, if_false] at h
      cases h

theorem escapingWrites_vals_mem {p : Prog} {X : Point → AState}
    {y : Nat} {t : Token} (h : (escapingWrites p X).vals y t) :
    ∃ pt, (X pt).vals y t := by
  unfold escapingWrites at h
  obtain ⟨b, -, hb⟩ := exitsJoin_vals_mem h
  exact ⟨exitPoint p b, hb⟩

/-- Where a token in the flow at a point comes from. -/
theorem flow_vals_cases {p : Prog} {X : Point → AState} {pt : Point}
    {y : Nat} {t : Token} (h : (flow p X pt).vals y t) :
    derivedVals p (X pt) y t ∨
    (∃ b i x, pt = (b, i + 1) ∧ (instrsOf p b)[i]? = some x ∧
      (transfer p (X (b, i)) x).vals y t) ∨
    (∃ b, pt = (b, 0) ∧
      ((∃ q, (enterBlock p q b (X (exitPoint p q))).vals y t) ∨
        (closureEntryState p X b).vals y t)) ∨
    ∃ pt', (X pt').vals y t := by
  obtain ⟨b, i⟩ := pt
  unfold flow at h
  simp only [AState.join, derivedState] at h
  rcases h with (((h | h) | h) | h) | h
  · exact Or.inl h
  · by_cases hpt : (b, i) = (0, 0)
    · simp only [hpt, if_true] at h
      cases h
    · simp only [hpt, if_false] at h
      cases h
  · cases i with
    | zero => cases h
    | succ i =>
      cases hx : (instrsOf p b)[i]? with
      | none =>
        simp only [hx] at h
        cases h
      | some x =>
        simp only [hx] at h
        cases hop : p.ops[x]? with
        | some op =>
          cases op with
          | callFn e =>
            simp only [hop, AState.join] at h
            rcases h with h | h
            · exact Or.inr (Or.inl ⟨b, i, x, rfl, hx, h⟩)
            · obtain ⟨b', -, hb'⟩ := exitsJoin_vals_mem h
              exact Or.inr (Or.inr (Or.inr ⟨exitPoint p b', hb'⟩))
          | _ =>
            simp only [hop] at h
            exact Or.inr (Or.inl ⟨b, i, x, rfl, hx, h⟩)
        | none =>
          simp only [hop] at h
          exact Or.inr (Or.inl ⟨b, i, x, rfl, hx, h⟩)
  · cases i with
    | zero =>
      by_cases hclo : (closureEntries p).contains b
      · simp only [hclo, if_true, AState.join] at h
        rcases h with h | h
        · obtain ⟨s, hs, hst⟩ := joinList_vals_mem h
          obtain ⟨q, -, rfl⟩ := List.mem_map.mp hs
          exact Or.inr (Or.inr (Or.inl ⟨b, rfl, Or.inl ⟨q, hst⟩⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨b, rfl, Or.inr h⟩))
      · simp only [hclo, Bool.false_eq_true, if_false] at h
        obtain ⟨s, hs, hst⟩ := joinList_vals_mem h
        obtain ⟨q, -, rfl⟩ := List.mem_map.mp hs
        exact Or.inr (Or.inr (Or.inl ⟨b, rfl, Or.inl ⟨q, hst⟩⟩))
    | succ i => cases h
  · exact Or.inr (Or.inr (Or.inr (escapingWrites_vals_mem h)))

/-- Where a token a transfer gives an id comes from: the state
before, the argument of a func literal call, or the instruction's
own result, whose token the form of the instruction decides where
`TokenKind` speaks. -/
theorem transfer_vals_kind {p : Prog} (hwf : p.wf = true)
    {s : AState} {x y : Nat} {t : Token}
    (hs : ∀ z u, s.vals z u → TokenKind p z u)
    (h : (transfer p s x).vals y t) : TokenKind p y t := by
  have hpreserve : ∀ {s' : AState}, (∀ z u, s'.vals z u → s.vals z u) →
      s'.vals y t → TokenKind p y t :=
    fun hsub hy => hs y t (hsub y t hy)
  cases hop : p.ops[x]? with
  | none =>
    unfold transfer at h
    simp only [hop] at h
    exact hs y t (by first | exact h | simpa [AState.setVal, AState.setCtx, havoc, hy] using h)
  | some op =>
    cases op with
    | unknown =>
      unfold transfer at h
      simp only [hop] at h
      by_cases hy : y = x
      · subst hy
        have ht : t = .unknown := by simpa [AState.setVal, AState.setCtx] using h
        unfold TokenKind
        simp only [hop, ht]
      · exact hs y t (by first | exact h | simpa [AState.setVal, AState.setCtx, havoc, hy] using h)
    | nilConst =>
      unfold transfer at h
      simp only [hop] at h
      by_cases hy : y = x
      · subst hy
        have ht : t = .nil := by simpa [AState.setVal] using h
        unfold TokenKind
        simp only [hop, ht]
      · exact hs y t (by first | exact h | simpa [AState.setVal, AState.setCtx, havoc, hy] using h)
    | call ei recv fresh =>
      unfold transfer at h
      simp only [hop] at h
      cases hcat : catalog[ei]? with
      | none =>
        simp only [hcat] at h
        by_cases hy : y = x
        · subst hy
          unfold TokenKind
          simp only [hop]
        · exact hs y t (by first | exact h | simpa [AState.setVal, AState.setCtx, havoc, hy] using h)
      | some e =>
        simp only [hcat] at h
        by_cases hy : y = x
        · subst hy
          unfold TokenKind
          simp only [hop]
        · -- A call transfer sets only its own id's value.
          have hne : (callTransfer p s x e recv (ctxOfBool fresh)).vals
              y t → s.vals y t := by
            intro h'
            cases recv with
            | none =>
              cases hrecv : e.recv with
              | none =>
                by_cases hmakes : makesObject e <;>
                  by_cases hresult : e.result = .none <;>
                  simpa [callTransfer, hrecv, hmakes, hresult,
                    AState.setVal, AState.joinProv, hy] using h'
              | event =>
                simpa [callTransfer, hrecv, AState.setVal, havoc, hy]
                  using h'
              | logger =>
                simpa [callTransfer, hrecv, AState.setVal, havoc, hy]
                  using h'
              | context =>
                simpa [callTransfer, hrecv, AState.setVal, havoc, hy]
                  using h'
            | some r =>
              cases heffect : e.effect with
              | setsSlot b =>
                cases b <;>
                  simpa [callTransfer, heffect, AState.setVal,
                    AState.joinProv, hy] using h'
              | unrelated =>
                by_cases hresult : e.result = .none <;>
                  simpa [callTransfer, heffect, hresult, AState.setVal,
                    hy] using h'
              | _ =>
                simpa [callTransfer, heffect, AState.setVal,
                  AState.joinProv, hy] using h'
          exact hs y t (hne h)
    | phi edges =>
      unfold transfer at h
      simp only [hop] at h
      exact hs y t (by first | exact h | simpa [AState.setVal, AState.setCtx, havoc, hy] using h)
    | litParam args =>
      unfold transfer at h
      simp only [hop] at h
      exact hs y t (by first | exact h | simpa [AState.setVal, AState.setCtx, havoc, hy] using h)
    | litCall param arg =>
      unfold transfer at h
      simp only [hop] at h
      by_cases hy : y = param
      · subst hy
        obtain ⟨args, hparam, -⟩ := Prog.wf_lit hwf hop
        unfold TokenKind
        simp only [hparam]
      · simp only [hy, if_false] at h
        by_cases hyx : y = x
        · subst hyx
          unfold TokenKind
          simp only [hop]
        · exact hs y t (by simpa [AState.setVal, hyx] using h)
    | root known =>
      cases known with
      | true =>
        unfold transfer at h
        simp only [hop] at h
        by_cases hy : y = x
        · subst hy
          have ht : t = .addr ⟨.site y, []⟩ := by simpa [AState.setVal] using h
          unfold TokenKind rootObj
          simp only [hop, ht, if_true]
        · exact hs y t (by first | exact h | simpa [AState.setVal, AState.setCtx, havoc, hy] using h)
      | false =>
        unfold transfer at h
        simp only [hop] at h
        exact hs y t h
    | fieldAddr base k =>
      unfold transfer at h
      simp only [hop] at h
      exact hs y t h
    | indexAddr base ix =>
      unfold transfer at h
      simp only [hop] at h
      exact hs y t h
    | store a v =>
      unfold transfer at h
      simp only [hop] at h
      exact hs y t (by cases hstrong : strongStore p a <;> simpa [storeTokens, hstrong] using h)
    | load a =>
      unfold transfer at h
      simp only [hop] at h
      by_cases hy : y = x
      · subst hy
        unfold TokenKind
        simp only [hop]
      · exact hs y t (by first | exact h | simpa [AState.setVal, AState.setCtx, havoc, hy] using h)
    | mkClosure entry =>
      unfold transfer at h
      simp only [hop] at h
      by_cases hy : y = x
      · subst hy
        have ht : t = .obj (.site y) := by simpa [AState.setVal] using h
        unfold TokenKind
        simp only [hop, ht]
      · exact hs y t (by first | exact h | simpa [AState.setVal, AState.setCtx, havoc, hy] using h)
    | callFn entry =>
      unfold transfer at h
      simp only [hop] at h
      exact hs y t h
    | deferFn entry =>
      unfold transfer at h
      simp only [hop] at h
      exact hs y t h

theorem enterBlock_vals_of_not_phi {p : Prog} {q b y : Nat}
    {s : AState} {t : Token}
    (hy : ∀ blk, p.blocks[b]? = some blk → y ∉ blk.phis)
    (h : (enterBlock p q b s).vals y t) : s.vals y t := by
  cases hb : p.blocks[b]? with
  | none => simp [enterBlock, hb] at h; cases h
  | some blk =>
    simp only [enterBlock, hb] at h
    rw [if_neg (hy blk hb)] at h
    exact h

/-- The token discipline holds in the least fixpoint. -/
theorem vals_kind_abstractStates {p : Prog} (hwf : p.wf = true)
    {pt : Point} {y : Nat} {t : Token}
    (h : (abstractStates p pt).vals y t) : TokenKind p y t := by
  let X : Point → AState := fun _ =>
    { AState.top with vals := fun z u => TokenKind p z u }
  have hX : PreFix p X := by
    intro pt'
    refine ⟨?_, fun c u _ => trivial, fun o q _ => trivial,
      fun z k _ => trivial, fun z _ => trivial⟩
    intro y t ht
    show TokenKind p y t
    rcases flow_vals_cases ht with h | h | h | h
    · -- Derived values of a disciplined id are its address, or none.
      unfold derivedVals at h
      cases hop : p.ops[y]? with
      | none => simp only [hop] at h
      | some op =>
        cases op with
        | root known =>
          cases known with
          | true =>
            simp only [hop] at h
            unfold TokenKind rootObj
            simp only [hop, h, if_true]
          | false =>
            simp only [hop] at h
            unfold TokenKind rootObj
            simp only [hop, h, Bool.false_eq_true, if_false]
        | unknown => simp only [hop] at h
        | nilConst => simp only [hop] at h
        | call ei recv fresh =>
          unfold TokenKind
          simp only [hop]
        | phi edges =>
          unfold TokenKind
          simp only [hop]
        | litParam args =>
          unfold TokenKind
          simp only [hop]
        | litCall param arg =>
          simp only [hop] at h
        | fieldAddr base k =>
          unfold TokenKind
          simp only [hop]
        | indexAddr base ix =>
          unfold TokenKind
          simp only [hop]
        | store a v => simp only [hop] at h
        | load a => simp only [hop] at h
        | mkClosure entry => simp only [hop] at h
        | callFn entry => simp only [hop] at h
        | deferFn entry => simp only [hop] at h
    · obtain ⟨b, i, x, -, -, hx⟩ := h
      exact transfer_vals_kind hwf (fun z u hu => hu) hx
    · obtain ⟨b, -, h⟩ := h
      rcases h with ⟨q, hq⟩ | hq
      · -- Entering a block: a Phi's kind is undecided, another id
        -- keeps the tokens it had.
        by_cases hy : ∃ blk, p.blocks[b]? = some blk ∧ y ∈ blk.phis
        · obtain ⟨blk, hb, hy⟩ := hy
          obtain ⟨edges, hphi⟩ := wf_phi_op hwf (by
            unfold phisOf
            rw [hb]
            exact hy)
          unfold TokenKind
          rw [hphi]
          trivial
        · exact enterBlock_vals_of_not_phi
            (fun blk hb hymem => hy ⟨blk, hb, hymem⟩) hq
      · obtain ⟨pt'', hpt''⟩ := closureEntryState_vals_mem hq
        exact hpt''
    · obtain ⟨pt'', hpt''⟩ := h
      exact hpt''
  have hle := abstractStates_le_preFix hX pt
  exact hle.1 y t h

theorem vals_root_abstractStates {p : Prog} (hwf : p.wf = true)
    {pt : Point} {y : Nat} {known : Bool} {t : Token}
    (hop : p.ops[y]? = some (.root known))
    (h : (abstractStates p pt).vals y t) :
    t = .addr ⟨rootObj y known, []⟩ := by
  have hk := vals_kind_abstractStates hwf h
  unfold TokenKind at hk
  simp only [hop] at hk
  exact hk

theorem vals_mkClosure_abstractStates {p : Prog} (hwf : p.wf = true)
    {pt : Point} {y e : Nat} {t : Token}
    (hop : p.ops[y]? = some (.mkClosure e))
    (h : (abstractStates p pt).vals y t) : t = .obj (.site y) := by
  have hk := vals_kind_abstractStates hwf h
  unfold TokenKind at hk
  simp only [hop] at hk
  exact hk

theorem vals_unknown_abstractStates {p : Prog} (hwf : p.wf = true)
    {pt : Point} {y : Nat} {t : Token}
    (hop : p.ops[y]? = some .unknown)
    (h : (abstractStates p pt).vals y t) : t = .unknown := by
  have hk := vals_kind_abstractStates hwf h
  unfold TokenKind at hk
  simp only [hop] at hk
  exact hk


/-! ## Holders and the concretization relation, revised

The first `Alpha` spoke of every mentioned identity. Preservation
shows that is too strong in three places, each with a run the
statement does not claim: a cell of an event object, which no
address holder can load; a root object, whose provenance is empty
and which logs nothing; and an identity mentioned only through a
value the analysis cannot see, whose token is `unknown` and which
is therefore never silent. What the proof needs is per holder: a
place that holds a value with a set of tokens the analysis gives
it. A holder whose tokens are all silent logs fine; a holder whose
tokens are all addresses reads a cell the analysis describes; a
root holder reads every cell of its instance. -/

/-- Every token a holder may hold is silent in the state. -/
def SilentCapable (a : AState) (T : AVal) : Prop :=
  ∀ t, T t → TokenSilent a t

/-- Every token a holder may hold is silent, but the object `aobj`,
whose provenance the step being taken may be replacing. This is
the holder a strong update must not leave behind: its tokens carry
no `unknown`, so nothing about it is unseen. -/
def SilentExcept (a : AState) (T : AVal) (aobj : AObj) : Prop :=
  ∀ t, T t → t = .obj aobj ∨ TokenSilent a t

/-- Every token a holder may hold is an address. -/
def AddressOnly (T : AVal) : Prop :=
  ∀ t, T t → ∃ c, t = .addr c

/-- A holder's token is one a havoc must spoil: the state can
reach it, so its provenance or its cell joins `unknown`, or the
holder is a cell a reachable address may write, so the cell
itself joins the unknown token and the holder stops being
silent. The second is the cell holder whose path no address id
names: a field of a variable, reached through the variable's own
address, which covers the field's cell. -/
def HolderReachTok (p : Prog) (a : AState) (T : AVal) (t : Token) :
    Prop :=
  ReachTok p a t ∨ t = .unknown ∨ t = .nil ∨
    ∃ c, (∀ u, T u → a.cells c u) ∧ ∃ c', ReachTok p a (.addr c') ∧
      cellCover p c' c ≠ .none

/-- The object `o` logs fine in the run: disabled, or carrying a
source. -/
def LoggedFineObj (s : CState) (o : Nat) : Prop :=
  ∃ pr, s.heap o = some pr ∧
    (pr.disabled = true ∨ Sources.meets Sources.all pr.src = true)

/-- A cell is loadable when a root holder names its instance: the
cells of a variable or a pointer parameter, at any path. The
instance is the holder's own, not another instance of the same
root object an earlier allocation made, whose cells the analysis
does not describe. -/
def LoadableCell (p : Prog) (R : Nat → AObj → Prop) (s : CState)
    (inst : Nat) (c : ACell) : Prop :=
  ∃ r known, p.ops[r]? = some (.root known) ∧ s.defs r ∧
    s.env r = .addr inst [] ∧ R inst c.obj ∧ c.obj = rootObj r known

/-- A holder: a place in the run that holds a value, with the
tokens the analysis gives that place. The environment and the
loadable cells are read in the current abstract state; a frame, a
deferred body and a closure snapshot are read in the abstract
state of the point they return to or enter, while their provenance
and cells are judged in the current state, which is where a write
in the body lands. -/
inductive Holder (p : Prog) (R : Nat → AObj → Prop) (s : CState)
    (a : AState) : CVal → AVal → Prop where
  | env {v : Nat} : s.defs v → operandOK p s.blk v →
      Holder p R s a (s.env v) (a.vals v)
  | cell {c : ACell} {inst : Nat} {path : List CSel} {w : CVal} :
      R inst c.obj → PathCorr s.iv path c.path →
      s.cells (inst, path) = some w → LoadableCell p R s inst c →
      Holder p R s a w (a.cells c)
  | frame {f : CFrame} {v : Nat} : f ∈ s.frames → f.defs v →
      operandOK p f.blk v →
      Holder p R s a (f.env v) ((abstractStates p (f.blk, f.idx)).vals v)
  | defer {d : Nat × (Nat → CVal) × (Nat → Prop)} {v : Nat}
      {known : Bool} : d ∈ s.defers → d.2.2 v →
      p.ops[v]? = some (.root known) →
      Holder p R s a (d.2.1 v) ((abstractStates p (d.1, 0)).vals v)
  | snap {m e v : Nat} {env : Nat → CVal} {defs : Nat → Prop}
      {known : Bool} : s.defs m → p.ops[m]? = some (Op.mkClosure e) →
      s.env m = .closure e env defs → defs v →
      p.ops[v]? = some (.root known) →
      Holder p R s a (env v) ((abstractStates p (e, 0)).vals v)

/-- A place in a run that holds a value: the environment, a
loadable cell, a frame, a deferred snapshot or a closure snapshot,
as `Holder` reads them without their tokens. The exception witness
is a place, not an environment id of the body: a Phi that redefines
the id, or a store into a cell, leaves the latest object held at a
place no body id names. -/
def HolderPlace (p : Prog) (R : Nat → AObj → Prop) (s : CState)
    (w : CVal) : Prop :=
  (∃ v, s.defs v ∧ operandOK p s.blk v ∧ w = s.env v) ∨
  (∃ inst path, s.cells (inst, path) = some w) ∨
  (∃ f ∈ s.frames, ∃ v, f.defs v ∧ operandOK p f.blk v ∧
    w = f.env v) ∨
  (∃ d ∈ s.defers, ∃ v known, d.2.2 v ∧
    p.ops[v]? = some (.root known) ∧ w = d.2.1 v) ∨
  (∃ m e env defs v known, s.defs m ∧
    p.ops[m]? = some (Op.mkClosure e) ∧
    s.env m = .closure e env defs ∧ defs v ∧
    p.ops[v]? = some (.root known) ∧ w = env v)

theorem Holder.place {p : Prog} {R : Nat → AObj → Prop}
    {s : CState} {a : AState} {w : CVal} {T : AVal}
    (h : Holder p R s a w T) : HolderPlace p R s w := by
  cases h with
  | env hdefs hok => exact Or.inl ⟨_, hdefs, hok, rfl⟩
  | cell hR hpath hcell hload =>
    exact Or.inr (Or.inl ⟨_, _, hcell⟩)
  | frame hf hdefs hok =>
    exact Or.inr (Or.inr (Or.inl ⟨_, hf, _, hdefs, hok, rfl⟩))
  | defer hd hdefs hroot =>
    exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨_, hd, _, _, hdefs, hroot, rfl⟩)))
  | snap hdefs hm henv hdefs' hroot =>
    exact Or.inr (Or.inr (Or.inr (Or.inr
      ⟨_, _, _, _, _, _, hdefs, hm, henv, hdefs', hroot, rfl⟩)))

/-- A holder of an address value, as `Holder` reads it but with
any written cell, not only a loadable one: what an unseen call
given the address can reach is every cell of the instance, and
the reading of those cells is `Alpha2`'s last clause. -/
inductive Holder2 (p : Prog) (R : Nat → AObj → Prop) (s : CState)
    (a : AState) : CVal → AVal → Prop where
  | env {v : Nat} : s.defs v → operandOK p s.blk v →
      Holder2 p R s a (s.env v) (a.vals v)
  | cell {c : ACell} {inst : Nat} {path : List CSel} {w : CVal} :
      R inst c.obj → PathCorr s.iv path c.path →
      s.cells (inst, path) = some w →
      Holder2 p R s a w (a.cells c)
  | frame {f : CFrame} {v : Nat} : f ∈ s.frames → f.defs v →
      operandOK p f.blk v →
      Holder2 p R s a (f.env v)
        ((abstractStates p (f.blk, f.idx)).vals v)
  | defer {d : Nat × (Nat → CVal) × (Nat → Prop)} {v : Nat}
      {known : Bool} : d ∈ s.defers → d.2.2 v →
      p.ops[v]? = some (.root known) →
      Holder2 p R s a (d.2.1 v) ((abstractStates p (d.1, 0)).vals v)
  | snap {m e v : Nat} {env : Nat → CVal} {defs : Nat → Prop}
      {known : Bool} : s.defs m → p.ops[m]? = some (Op.mkClosure e) →
      s.env m = .closure e env defs → defs v →
      p.ops[v]? = some (.root known) →
      Holder2 p R s a (env v) ((abstractStates p (e, 0)).vals v)

theorem Holder2.place {p : Prog} {R : Nat → AObj → Prop}
    {s : CState} {a : AState} {w : CVal} {T : AVal}
    (h : Holder2 p R s a w T) : HolderPlace p R s w := by
  cases h with
  | env hdefs hok => exact Or.inl ⟨_, hdefs, hok, rfl⟩
  | cell hR hpath hcell =>
    exact Or.inr (Or.inl ⟨_, _, hcell⟩)
  | frame hf hdefs hok =>
    exact Or.inr (Or.inr (Or.inl ⟨_, hf, _, hdefs, hok, rfl⟩))
  | defer hd hdefs hroot =>
    exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨_, hd, _, _, hdefs, hroot, rfl⟩)))
  | snap hdefs hm henv hdefs' hroot =>
    exact Or.inr (Or.inr (Or.inr (Or.inr
      ⟨_, _, _, _, _, _, hdefs, hm, henv, hdefs', hroot, rfl⟩)))

/-- The concretization relation the proof preserves. Values and
definedness as before; a silent holder of an object logs fine; an
address holder reads the cell it names; a root holder reads every
cell of its instance, at every path. -/
def Alpha2 (p : Prog) (R : Nat → AObj → Prop) (s : CState)
    (a : AState) : Prop :=
  (∀ v, s.defs v → ∃ t, ValToken p R s.iv (s.env v) t ∧ a.vals v t) ∧
  (∀ v, s.defs v → a.defs v) ∧
  (∀ w T, Holder p R s a w T → SilentCapable a T →
    ∀ o aobj, w = .obj o → T (.obj aobj) →
    ValToken p R s.iv w (.obj aobj) → LoggedFineObj s o) ∧
  (∀ w T, Holder p R s a w T → AddressOnly T →
    ∀ inst path, w = .addr inst path →
    ∃ o path', T (.addr ⟨o, path'⟩) ∧
      ValToken p R s.iv w (.addr ⟨o, path'⟩) ∧
      (∀ v, s.cells (inst, path) = some v →
        ∃ t, ValToken p R s.iv v t ∧ a.cells ⟨o, path'⟩ t) ∧
      (s.cells (inst, path) = none →
        a.cells ⟨o, path'⟩ .nil ∨ a.cells ⟨o, path'⟩ .unknown)) ∧
  (∀ r known inst, p.ops[r]? = some (.root known) → s.defs r →
    s.env r = .addr inst [] → R inst (rootObj r known) →
    ∀ path path', PathCorr s.iv path path' →
    (∀ v, s.cells (inst, path) = some v →
      ∃ t, ValToken p R s.iv v t ∧ a.cells ⟨rootObj r known, path'⟩ t) ∧
    (s.cells (inst, path) = none →
      a.cells ⟨rootObj r known, path'⟩ .nil ∨
        a.cells ⟨rootObj r known, path'⟩ .unknown)) ∧
  (∀ inst path o path', R inst o → PathCorr s.iv path path' →
    ∀ w T path₀, Holder2 p R s a w T → w = .addr inst path₀ →
    (∃ o' path'', T (.addr ⟨o', path''⟩) ∧ R inst o' ∧
      (∀ v, s.cells (inst, path) = some v →
        ∃ t, ValToken p R s.iv v t ∧ a.cells ⟨o, path'⟩ t) ∧
      (s.cells (inst, path) = none →
        a.cells ⟨o, path'⟩ .nil ∨ a.cells ⟨o, path'⟩ .unknown)) ∨
    (T .unknown ∧
      (∀ v, s.cells (inst, path) = some v →
        ∃ t, ValToken p R s.iv v t ∧
          (a.cells ⟨o, path'⟩ t ∨ t = .unknown)) ∧
      (s.cells (inst, path) = none →
        a.cells ⟨o, path'⟩ .nil ∨ a.cells ⟨o, path'⟩ .unknown ∨
          True)))

/-- The relation is monotone in the abstract state, where the
holder tokens do not change: cells and provenance grow, and a
silent holder stays silent only where its tokens' provenance does
not grow past must-context, which monotonicity alone does not
give. The parts that are monotone are values, definedness and
cells. -/
theorem Alpha2.mono_cells {p : Prog} {R : Nat → AObj → Prop}
    {s : CState} {a a' : AState} (h : Alpha2 p R s a) (hle : a.le a') :
    (∀ v, s.defs v → ∃ t, ValToken p R s.iv (s.env v) t ∧ a'.vals v t) ∧
    (∀ v, s.defs v → a'.defs v) ∧
    (∀ r known inst, p.ops[r]? = some (.root known) → s.defs r →
      s.env r = .addr inst [] → R inst (rootObj r known) →
      ∀ path path', PathCorr s.iv path path' →
      (∀ v, s.cells (inst, path) = some v →
        ∃ t, ValToken p R s.iv v t ∧
          a'.cells ⟨rootObj r known, path'⟩ t) ∧
      (s.cells (inst, path) = none →
        a'.cells ⟨rootObj r known, path'⟩ .nil ∨
          a'.cells ⟨rootObj r known, path'⟩ .unknown)) :=
  ⟨fun v hv => by
     obtain ⟨t, ht, ha⟩ := h.1 v hv
     exact ⟨t, ht, hle.1 v t ha⟩,
   fun v hv => hle.2.2.2.2 v (h.2.1 v hv),
   fun r known inst hr hdefs henv hR path path' hpath =>
     ⟨fun v hv => by
        obtain ⟨t, ht, ha⟩ :=
          (h.2.2.2.2.1 r known inst hr hdefs henv hR path path' hpath).1 v hv
        exact ⟨t, ht, hle.2.1 _ t ha⟩,
      fun hv =>
        ((h.2.2.2.2.1 r known inst hr hdefs henv hR path path' hpath).2
          hv).elim
          (fun ha => Or.inl (hle.2.1 _ _ ha))
          (fun ha => Or.inr (hle.2.1 _ _ ha))⟩⟩

/-! ## The ghost state of the invariant

What a run state does not say and the proof needs: which
instruction points have executed, for a strong update in the
function, whose site is made once; the epoch of each closure
entry, how many times its body has been entered, and the epoch
and identity of the latest allocation of each site, for a strong
update in a body, whose site is made once per entry and whose
earlier instances no holder the analysis can see still holds. -/

/-- The point `pt` is behind the run: later in its block or in a
block that follows it, behind a frame of a body the run is in,
or in a closure body, whose points a return leaves behind. -/
def Before (p : Prog) (pt : Point) (s : CState) : Prop :=
  p.afterPt pt s.blk s.idx = true ∨
    (∃ f ∈ s.frames, p.afterPt pt f.blk f.idx = true) ∨
    (∃ e ∈ closureEntries p, pt.1 ∈ bodyBlocks p e)

structure Ghost where
  /-- Instruction points executed so far. -/
  exec : Point → Prop
  /-- How many times each closure entry has been entered. -/
  epoch : Nat → Nat
  /-- The epoch in which each site was last allocated, for a site
  in a closure body; `0` for a site in the function. -/
  allocEpoch : Nat → Nat
  /-- The identity each site last allocated. -/
  latest : Nat → Option Nat
  /-- The epoch in which each identity was allocated, for an
  identity a body site allocated. -/
  instEpoch : Nat → Nat

/-- A site whose provenance a strong update may replace: a site
`strongObject` allows, or an unknown object, whose origin is one
instance. -/
def StrongAObj (p : Prog) : AObj → Prop
  | .site x => strongObject p x = true
  | .unknown _ _ => True

/-- A frame's origin is the entry that made it: a call of the body
just before the return point, an escaping body, or a deferred body
at a return of the function. -/
def FrameOriginValid (p : Prog) (f : CFrame) : Prop :=
  f.origin.entry ∈ closureEntries p ∧
  match f.origin with
  | .callFn e => ∃ x i : Nat, f.idx = i + 1 ∧
      (instrsOf p f.blk)[i]? = some x ∧
      p.ops[x]? = some (.callFn e)
  | .esc e => p.escaping e = true
  | .pop e => p.succsOf f.blk = [] ∧
      f.idx = (instrsOf p f.blk).length ∧
      ∃ b i x : Nat, (instrsOf p b)[i]? = some x ∧
        p.ops[x]? = some (.deferFn e)

/-- Where a defined id was defined: a root, an instruction or a
Phi of the block's region, or a func literal's parameter in the
function. A body therefore defines no caller id and no parameter,
which is what lets a frame value persist through it. -/
def DefsOrigin (p : Prog) (blk v : Nat) : Prop :=
  (∃ known, p.ops[v]? = some (.root known)) ∨
  (∃ b, regionSame p blk b ∧
    (v ∈ instrsOf p b ∨ v ∈ phisOf p b)) ∨
  (∃ args, p.ops[v]? = some (Op.litParam args) ∧
    p.cloOf blk = false)

/-- The invariant of a run state, at the least fixpoint state of
its point. -/
structure Inv (p : Prog) (s : CState) where
  R : Nat → AObj → Prop
  ghost : Ghost
  /-- The abstract state the invariant is read in: the least
  fixpoint state of the point, except at a return a deferred body
  has just run at, where it also joins the closure bodies' exits,
  as the next deferred body's entry does. No instruction stands
  there, so no verdict is read there. -/
  a : AState
  alpha : Alpha2 p R s a
  /-- The invariant state is the point's, except at a return a
  deferred body has just run at, where it joins the closure
  bodies' exits. -/
  alphaPoint : a = abstractStates p (s.blk, s.idx) ∨
    ((instrsOf p s.blk)[s.idx]? = none ∧ p.succsOf s.blk = [] ∧
      s.frames = [] ∧ s.defers ≠ [] ∧
      a = (abstractStates p (s.blk, s.idx)).join
        (exitsJoin p (abstractStates p)
          ((closureEntries p).flatMap (bodyBlocks p))))
  /-- The invariant state is below the point's, except at a return
  a deferred body has just run at, where it is below the point's
  joined with the closure bodies' exits. -/
  a_le : a.le (abstractStates p (s.blk, s.idx)) ∨
    ((instrsOf p s.blk)[s.idx]? = none ∧ p.succsOf s.blk = [] ∧
      s.frames = [] ∧ s.defers ≠ [] ∧
      a.le ((abstractStates p (s.blk, s.idx)).join
        (exitsJoin p (abstractStates p)
          ((closureEntries p).flatMap (bodyBlocks p)))))
  /-- The invariant state is closed under derived values. -/
  aClosed : Closed p a
  /-- The point is in the program. -/
  pointValid : s.blk < p.blocks.length ∧
    s.idx ≤ (instrsOf p s.blk).length
  /-- Two abstract objects of one identity may alias. -/
  aliasComplete : ∀ o a a', R o a → R o a' →
    a = a' ∨ mayAlias p a a' = true
  /-- An unknown object is one instance. -/
  unknownUnique : ∀ o o' origin ty, R o (.unknown origin ty) →
    R o' (.unknown origin ty) → o = o'
  /-- An unknown object is a pointer parameter's. -/
  unknownOrigin : ∀ o origin ty, R o (.unknown origin ty) →
    ty = .other 0 ∧ p.ops[origin]? = some (.root false)
  /-- A site object is allocated by a call or a variable made. -/
  siteOrigin : ∀ o x, R o (.site x) →
    (∃ ei recv fresh, p.ops[x]? = some (.call ei recv fresh)) ∨
      p.ops[x]? = some (.root true)
  /-- A root holder's instance is its root object. -/
  rootRel : ∀ r known inst, p.ops[r]? = some (.root known) →
    s.defs r → s.env r = .addr inst [] → R inst (rootObj r known)
  /-- A defined id may be read in the current block. -/
  defsOperandOK : ∀ v, s.defs v → operandOK p s.blk v
  /-- No defined id is an address naming a place. -/
  defsShape : ∀ v, s.defs v →
    (∀ b k, p.ops[v]? ≠ some (.fieldAddr b k)) ∧
    (∀ b ix, p.ops[v]? ≠ some (.indexAddr b ix))
  defsOrigin : ∀ v, s.defs v → DefsOrigin p s.blk v
  /-- A defined `mkClosure` holds the snapshot it made: the roots
  its body captures, each holding its instance's address. -/
  snapShape : ∀ m e, p.ops[m]? = some (Op.mkClosure e) → s.defs m →
    ∃ env defs, s.env m = .closure e env defs ∧
      ∀ v, defs v → capturedBy p e v = true ∧ s.defs v ∧
        ∃ known inst, p.ops[v]? = some (.root known) ∧
          env v = .addr inst [] ∧ R inst (rootObj v known)
  /-- A deferred body is a snapshot a `mkClosure` made, of the
  roots it captures. -/
  deferShape : ∀ d ∈ s.defers, ∃ m : Nat, p.ops[m]? = some (Op.mkClosure d.1) ∧
    (∃ b i x : Nat, (instrsOf p b)[i]? = some x ∧
      p.ops[x]? = some (Op.deferFn d.1)) ∧
    ∀ v, d.2.2 v → capturedBy p d.1 v = true ∧
      ∃ known inst, p.ops[v]? = some (.root known) ∧
        d.2.1 v = .addr inst [] ∧ R inst (rootObj v known)
  /-- A frame's values are described at the point it returns to,
  and a `mkClosure` it holds is the snapshot it made. -/
  frameVals : ∀ f ∈ s.frames,
    f.blk < p.blocks.length ∧ f.idx ≤ (instrsOf p f.blk).length ∧
    (∀ o, ∃ q, (abstractStates p (f.blk, f.idx)).prov o q) ∧
    (∀ v, f.defs v →
      (∃ t, ValToken p R s.iv (f.env v) t ∧
        (abstractStates p (f.blk, f.idx)).vals v t) ∧
      (abstractStates p (f.blk, f.idx)).defs v ∧
      operandOK p f.blk v ∧
      (∀ b k, p.ops[v]? ≠ some (.fieldAddr b k)) ∧
      (∀ b ix, p.ops[v]? ≠ some (.indexAddr b ix))) ∧
    (∀ m e, p.ops[m]? = some (Op.mkClosure e) → f.defs m →
      ∃ env defs, f.env m = .closure e env defs ∧
        ∀ v, defs v → capturedBy p e v = true ∧ f.defs v ∧
          ∃ known inst, p.ops[v]? = some (.root known) ∧
            env v = .addr inst [] ∧ R inst (rootObj v known)) ∧
    (∀ v, f.defs v → DefsOrigin p f.blk v)
  /-- A frame's defined values persist in the invariant state: the
  tokens the return point gives a frame value are in the state the
  body is read in, so a havoc there reaches them. The entry state
  joins the call point, the body's transfers do not replace a
  caller value, and the tokens the return point gains from the
  body's exits and the escaping writes are at the entry
  (`BodyQual.return_vals_entry`). -/
  framePersist : ∀ f ∈ s.frames, ∀ v, f.defs v →
    a.defs v ∧ ∀ t, (abstractStates p (f.blk, f.idx)).vals v t →
      a.vals v t
  /-- Each frame's origin is valid, the run is in the top frame's
  body, and each frame below the top returns into the body of the
  frame below it. -/
  frameOriginValid : ∀ f ∈ s.frames, FrameOriginValid p f
  topBody : ∀ f rest, s.frames = f :: rest →
    s.blk ∈ bodyBlocks p f.origin.entry
  stackBody : ∀ f g rest, s.frames = f :: g :: rest →
    f.blk ∈ bodyBlocks p g.origin.entry
  /-- Executed points are behind the run, and a site identity was
  allocated at an executed point. -/
  execBefore : ∀ pt, ghost.exec pt → Before p pt s
  allocExec : ∀ x inst, R inst (.site x) →
    ∃ pt, ghost.exec pt ∧ (instrsOf p pt.1)[pt.2]? = some x
  /-- The latest allocation of a site is related to it, and an
  identity of a body site was allocated in the epoch it says. -/
  latestRel : ∀ x inst, ghost.latest x = some inst → R inst (.site x)
  /-- The same for an address holder of a cell a strong store may
  replace. -/
  uniqueAddrHolder : ∀ addrId c, strongStore p addrId = some c →
    ∀ w T w' T', Holder p R s a w T →
      Holder p R s a w' T' →
      AddressOnly T → AddressOnly T' →
      ∀ inst path inst' path', w = .addr inst path →
      w' = .addr inst' path' → T (.addr c) → T' (.addr c) →
      ValToken p R s.iv w (.addr c) →
      ValToken p R s.iv w' (.addr c) → inst = inst'
  /-- A cell a strong store may replace has one instance: its
  object is an unknown object, one instance by `unknownUnique`,
  or a root variable's site, allocated once where the strong
  condition holds.  This is what `uniqueAddrHolder` is read from,
  and what an allocation step must keep. -/
  strongStoreUnique : ∀ addrId c, strongStore p addrId = some c →
    ∀ inst inst', R inst c.obj → R inst' c.obj → inst = inst'
  /-- A holder silent but for a strong object that is not silent
  yet either logs fine already — a holder that gained the object's
  token by a flow join, holding another instance the analysis
  cannot name — or holds the latest instance its site made, in
  the epoch that made it where the site is in a closure body, by
  an id the body defines. The first is what a strong update
  leaves fine; the second is the instance it makes fine. An
  unknown object is one instance by `unknownUnique`. Or the
  object's provenance already carries `unknown`, as a havoc that
  changed the holder's heap joined it: no strong update is about
  to make that holder silent without replacing the provenance,
  and the replacement is where the latest instance is read. -/
  exceptionLatest : ∀ w T, Holder p R s a w T → ∀ except,
    SilentExcept a T except → ¬ TokenSilent a (.obj except) →
    ∀ o, w = .obj o →
    ValToken p R s.iv w (.obj except) → StrongAObj p except →
    LoggedFineObj s o ∨
    (∃ x, except = .site x ∧ ghost.latest x = some o ∧
      ∀ e, (∃ b ∈ bodyBlocks p e, x ∈ instrsOf p b) →
        ghost.instEpoch o = ghost.allocEpoch x ∧
        ghost.allocEpoch x ≤ ghost.epoch e ∧
        HolderPlace p R s w) ∨
    (∃ origin ty, except = .unknown origin ty) ∨
    a.prov except .unknown
  /-- A receiver whose chain origin is a site a strong update may
  replace holds the latest instance that site made, where it
  holds an object. The strong condition is what the use needs
  (`strongProvObject` asks it too), and without it the field is
  false: a chain receiver defined in one iteration of a loop
  still holds that iteration's event after the site is made
  again in the next, and the latest instance is the new one. -/
  chainLatest : ∀ r x, chainOrigin p p.ops.length r = some x →
    strongObject p x = true →
    s.defs r → ∀ o, s.env r = .obj o → ghost.latest x = some o
  /-- Every object has a provenance in the invariant state: the
  entry state gives each one `none` or `unknown`, and each
  component a step is read in keeps it nonempty. -/
  provAll : ∀ o, ∃ q, a.prov o q
  /-- With no frame, the run is in the function, and the one
  frame of a run in a body returns to the function: a deferred
  body runs at a return of the function, not of a body. -/
  funcRegion : s.frames = [] → p.cloOf s.blk = false
  frameRegion : ∀ f, s.frames = [f] → p.cloOf f.blk = false
  /-- A known holder's object has a provenance in the state. -/
  provNonempty : ∀ w T aobj,
    Holder p R s a w T →
    ∀ o, w = .obj o → T (.obj aobj) →
    ValToken p R s.iv w (.obj aobj) →
    ∃ q, a.prov aobj q
  /-- Every object token a holder the analysis can see holds has a
  provenance in the state: a silent token there was silent at the
  component it came from, whose provenance the concrete receiver
  kept nonempty. -/
  provTokens : ∀ w T, Holder p R s a w T → ∀ a₁ : AState,
    (SilentCapable a₁ T ∨ (∃ except, SilentExcept a₁ T except) ∨
      AddressOnly T) →
    ∀ o, T (.obj o) → ∃ q, a.prov o q
  /-- The same for an object token the point's state gives the
  holder's id or cell, gained by a flow join there: its provenance
  at the point is nonempty, as the concrete receiver at the
  component it came from kept it. -/
  provPoint : ∀ w T, Holder p R s a w T → ∀ a₁ : AState,
    (SilentCapable a₁ T ∨ (∃ except, SilentExcept a₁ T except) ∨
      AddressOnly T) →
    (∀ v, operandOK p s.blk v → s.defs v → w = s.env v →
      ∀ o, (abstractStates p (s.blk, s.idx)).vals v (.obj o) →
        ∃ q, (abstractStates p (s.blk, s.idx)).prov o q) ∧
    (∀ c inst path, LoadableCell p R s inst c → R inst c.obj →
      PathCorr s.iv path c.path → s.cells (inst, path) = some w →
      ∀ o, (abstractStates p (s.blk, s.idx)).cells c (.obj o) →
        ∃ q, (abstractStates p (s.blk, s.idx)).prov o q)
  /-- A holder silent but for one object logs fine, unless the
  object it holds is that one or an alias of it a flow join gave
  the holder and it is not silent yet: the holder a strong
  `Ctx` or `Discard` is about to make fine, and the only holder
  whose silence the analysis has not yet earned. The object need
  not be strong: a havoc that changes the holder's heap joins
  `unknown` into the provenance of every object it may alias,
  strong or not, and leaves the holder silent but for that
  object with a heap that no longer logs fine. The exception
  token need not stand among the holder's tokens: a frame entered
  from a return where a deferred body has run holds the return
  point's tokens, and the exception token may stand only in the
  join with the bodies' exits that the holder there held. -/
  holderFine : ∀ w T, Holder p R s a w T → ∀ except,
    SilentExcept a T except → ∀ o bobj, w = .obj o →
    T (.obj bobj) → ValToken p R s.iv w (.obj bobj) →
    LoggedFineObj s o ∨
      ((bobj = except ∨ mayAlias p bobj except = true) ∧
        ¬ TokenSilent a (.obj except) ∧
        R o except)
  /-- At a return where a deferred body has just run, the
  invariant state joins the closure bodies' exits, and a value
  there is silent but for one object on the return point's tokens
  alone: the frame a body entered from there holds those tokens,
  not the join's, so holder fine and the exception witness are
  read on them.  Away from such a return the fields say nothing:
  on a subset of a holder's tokens in general they are false, a
  token a flow join gave the holder being silent where the holder
  itself is not. -/
  holderFineCurrent :
    ((instrsOf p s.blk)[s.idx]? = none ∧ p.succsOf s.blk = [] ∧
      s.frames = [] ∧ s.defers ≠ [] ∧
      a = (abstractStates p (s.blk, s.idx)).join
        (exitsJoin p (abstractStates p)
          ((closureEntries p).flatMap (bodyBlocks p)))) →
    ∀ v, s.defs v → operandOK p s.blk v → ∀ except,
      SilentExcept a ((abstractStates p (s.blk, s.idx)).vals v)
        except →
      ∀ o bobj, s.env v = .obj o →
      (abstractStates p (s.blk, s.idx)).vals v (.obj bobj) →
      ValToken p R s.iv (s.env v) (.obj bobj) →
      LoggedFineObj s o ∨
        ((bobj = except ∨ mayAlias p bobj except = true) ∧
          ¬ TokenSilent a (.obj except) ∧ R o except)
  exceptionLatestCurrent :
    ((instrsOf p s.blk)[s.idx]? = none ∧ p.succsOf s.blk = [] ∧
      s.frames = [] ∧ s.defers ≠ [] ∧
      a = (abstractStates p (s.blk, s.idx)).join
        (exitsJoin p (abstractStates p)
          ((closureEntries p).flatMap (bodyBlocks p)))) →
    ∀ v, s.defs v → operandOK p s.blk v → ∀ except,
      SilentExcept a ((abstractStates p (s.blk, s.idx)).vals v)
        except →
      ¬ TokenSilent a (.obj except) →
      ∀ o, s.env v = .obj o →
      ValToken p R s.iv (s.env v) (.obj except) →
      StrongAObj p except →
      LoggedFineObj s o ∨
      (∃ x, except = .site x ∧ ghost.latest x = some o ∧
        ∀ e, (∃ b ∈ bodyBlocks p e, x ∈ instrsOf p b) →
          ghost.instEpoch o = ghost.allocEpoch x ∧
          ghost.allocEpoch x ≤ ghost.epoch e ∧
          HolderPlace p R s (s.env v)) ∨
      (∃ origin ty, except = .unknown origin ty) ∨
      a.prov except .unknown
  /-- At such a return, a defined value still holds a token of
  its value at the return point itself, is defined there, and
  every object has a provenance there: the frame a body is
  entered with from there returns to that point, and its values
  are read there.  The join's token may be one a body exit gave
  the value, which the return point does not hold. -/
  valsCurrentToken :
    ((instrsOf p s.blk)[s.idx]? = none ∧ p.succsOf s.blk = [] ∧
      s.frames = [] ∧ s.defers ≠ [] ∧
      a = (abstractStates p (s.blk, s.idx)).join
        (exitsJoin p (abstractStates p)
          ((closureEntries p).flatMap (bodyBlocks p)))) →
    (∀ v, s.defs v →
      (∃ t, ValToken p R s.iv (s.env v) t ∧
        (abstractStates p (s.blk, s.idx)).vals v t) ∧
      (abstractStates p (s.blk, s.idx)).defs v) ∧
    ∀ o, ∃ q, (abstractStates p (s.blk, s.idx)).prov o q

  /-- Every written cell's content holds a token in every cell
  naming its instance at a corresponding path, and an unwritten
  cell reads nil or unknown there: a store joins the stored
  tokens into every cell it covers, a fresh instance's cells read
  nil, and a havoc joins unknown into the cells it changes.  No
  holder of the address is needed: the reading is what a holder
  of the content is read by, as a snapshot's root cell whose
  variable has since been made again. -/
  alphaCellsToken : ∀ inst path o path', R inst o →
    PathCorr s.iv path path' →
    (∀ w, s.cells (inst, path) = some w →
      ∃ t, ValToken p R s.iv w t ∧ a.cells ⟨o, path'⟩ t) ∧
    (s.cells (inst, path) = none →
      a.cells ⟨o, path'⟩ .nil ∨ a.cells ⟨o, path'⟩ .unknown)
  /-- Holder fine and the exception witness for a holder in any
  written cell, not only a loadable one: a snapshot's root cell
  still holds its content after the variable is made again, and
  entering the body reads that content silent but for one object
  where the current root's cell does not name it. -/
  holderFine2 : ∀ w T, Holder2 p R s a w T → ∀ except,
    SilentExcept a T except → ∀ o bobj, w = .obj o →
    T (.obj bobj) → ValToken p R s.iv w (.obj bobj) →
    LoggedFineObj s o ∨
      ((bobj = except ∨ mayAlias p bobj except = true) ∧
        ¬ TokenSilent a (.obj except) ∧
        R o except)
  exceptionLatest2 : ∀ w T, Holder2 p R s a w T → ∀ except,
    SilentExcept a T except → ¬ TokenSilent a (.obj except) →
    ∀ o, w = .obj o →
    ValToken p R s.iv w (.obj except) → StrongAObj p except →
    LoggedFineObj s o ∨
    (∃ x, except = .site x ∧ ghost.latest x = some o ∧
      ∀ e, (∃ b ∈ bodyBlocks p e, x ∈ instrsOf p b) →
        ghost.instEpoch o = ghost.allocEpoch x ∧
        ghost.allocEpoch x ≤ ghost.epoch e ∧
        HolderPlace p R s w) ∨
    (∃ origin ty, except = .unknown origin ty) ∨
    a.prov except .unknown
  /-- A holder the analysis can see holds tokens the state can
  reach, but nil and the unknown token: what a havoc must join
  `unknown` into, for the holder to stop being silent. -/
  holderReach : ∀ w T, Holder p R s a w T →
    (SilentCapable a T ∨ (∃ aobj, SilentExcept a T aobj) ∨
      AddressOnly T) →
    ∀ t, T t → HolderReachTok p a T t
  /-- A root a holder holds the address of is defined in the
  invariant state, so its address token is reachable there: a
  root of the environment, of a frame, of a deferred body, or
  captured by a closure the environment holds. -/
  rootHolderDefs : ∀ r known, p.ops[r]? = some (.root known) →
    (∃ inst, (s.defs r ∧ s.env r = .addr inst []) ∨
      (∃ f ∈ s.frames, f.defs r ∧ f.env r = .addr inst []) ∨
      (∃ d ∈ s.defers, d.2.2 r ∧ d.2.1 r = .addr inst []) ∨
      (∃ m e env defs, s.defs m ∧ p.ops[m]? = some (Op.mkClosure e) ∧
        s.env m = .closure e env defs ∧ defs r ∧
        env r = .addr inst [])) →
    a.defs r

/-! ## The flow components at the least fixpoint

Each contribution to a point is below the least fixpoint there:
the transfer of the instruction before it, where a call's receiver
holds a token, which a run reaching the call gives; the edges into
a block; a closure body's entry state and the writes it joins
back; and the escaping bodies' writes at every point. -/

theorem sequential_le_abstractStates {p : Prog} {b i x : Nat}
    (hx : (instrsOf p b)[i]? = some x)
    (htok : ∀ ei r fresh, p.ops[x]? = some (.call ei (some r) fresh) →
      ∃ t, (abstractStates p (b, i)).vals r t) :
    (transfer p (abstractStates p (b, i)) x).le
      (abstractStates p (b, i + 1)) :=
  component_le_abstractStates
    (comp := fun X => transfer p (X (b, i)) x)
    (fun X hX => transfer_mono (closed_abstractStates p (b, i))
      (abstractStates_le_preFix hX (b, i)) htok)
    (fun X => sequential_le_flow hx)

theorem callFn_le_abstractStates {p : Prog} {b i x e : Nat}
    (hx : (instrsOf p b)[i]? = some x)
    (hop : p.ops[x]? = some (.callFn e)) :
    ((transfer p (abstractStates p (b, i)) x).join
      (exitsJoin p (abstractStates p) (bodyBlocks p e))).le
      (abstractStates p (b, i + 1)) :=
  component_le_abstractStates
    (comp := fun X => (transfer p (X (b, i)) x).join
      (exitsJoin p X (bodyBlocks p e)))
    (fun X hX => AState.join_mono
      (transfer_mono (closed_abstractStates p (b, i))
        (abstractStates_le_preFix hX (b, i))
        (fun ei r fresh hcall => by rw [hop] at hcall; cases hcall))
      (exitsJoin_mono (fun pt => abstractStates_le_preFix hX pt) _))
    (fun X => AState.join_le (sequential_le_flow hx)
      (bodyExits_le_flow hx hop))

theorem enter_le_abstractStates {p : Prog} (hwf : p.wf = true)
    {q b : Nat} {blk : Block} (hb : p.blocks[q]? = some blk)
    (hsucc : b ∈ blk.succs) :
    (enterBlock p q b (abstractStates p (exitPoint p q))).le
      (abstractStates p (b, 0)) := by
  obtain ⟨bt, hbt, hpred⟩ := Prog.wf_succ hwf hb hsucc
  refine component_le_abstractStates
    (comp := fun X => enterBlock p q b (X (exitPoint p q)))
    (fun X hX => enterBlock_mono
      (abstractStates_le_preFix hX (exitPoint p q))) (fun X => ?_)
  refine AState.le_trans ?_ (entry_le_flow p X b)
  refine AState.le_joinList_of_mem ?_
  refine List.mem_map.mpr ⟨q, ?_, rfl⟩
  simp only [hbt, Option.map_some, Option.getD_some]
  exact hpred

theorem closureEntry_le_abstractStates {p : Prog} {b : Nat}
    (h : (closureEntries p).contains b = true) :
    (closureEntryState p (abstractStates p) b).le
      (abstractStates p (b, 0)) :=
  component_le_abstractStates
    (comp := fun X => closureEntryState p X b)
    (fun X hX => closureEntryState_mono
      (fun pt => abstractStates_le_preFix hX pt) b)
    (fun X => closureEntry_le_flow h)

theorem escapingWrites_le_abstractStates (p : Prog) (pt : Point) :
    (escapingWrites p (abstractStates p)).le (abstractStates p pt) :=
  component_le_abstractStates
    (comp := fun X => escapingWrites p X)
    (fun X hX => escapingWrites_mono
      (fun pt' => abstractStates_le_preFix hX pt'))
    (fun X => escapingWrites_le_flow p X pt)

/-- The called part of a closure body's entry state is below it. -/
theorem called_le_closureEntryState (p : Prog) (X : Point → AState)
    (e : Nat) :
    (AState.joinList
      ((pointsOf p fun op => op == .callFn e).map X)).le
      (closureEntryState p X e) := by
  unfold closureEntryState
  exact AState.le_trans (AState.le_join_left _ _)
    (AState.le_join_left _ _)

/-- The deferred part of a closure body's entry state is below it,
where the body is deferred somewhere. -/
theorem deferred_le_closureEntryState {p : Prog} {X : Point → AState}
    {e : Nat}
    (hne : (pointsOf p fun op => op == .deferFn e).isEmpty = false) :
    ((exitsJoin p X
      ((List.range p.blocks.length).filter fun b =>
        !(p.cloOf b) && (p.succsOf b).isEmpty)).join
      (exitsJoin p X ((closureEntries p).flatMap (bodyBlocks p)))).le
      (closureEntryState p X e) := by
  unfold closureEntryState
  simp only [hne, Bool.false_eq_true, if_false]
  exact AState.le_trans (AState.le_join_right _ _)
    (AState.le_join_left _ _)

/-- The escaping part of a closure body's entry state is below it,
where the body escapes. -/
theorem escaping_le_closureEntryState {p : Prog} {X : Point → AState}
    {e : Nat} (hesc : p.escaping e = true) :
    (AState.joinList ((allPoints p).map X)).le
      (closureEntryState p X e) := by
  unfold closureEntryState
  simp only [hesc, if_true]
  exact AState.le_join_right _ _

/-- A point of the program is among all points. -/
theorem mem_allPoints {p : Prog} {b i : Nat}
    (hb : b < p.blocks.length) (hi : i ≤ (instrsOf p b).length) :
    (b, i) ∈ allPoints p := by
  unfold allPoints
  refine List.mem_flatMap.mpr ⟨b, List.mem_range.mpr hb, ?_⟩
  refine List.mem_map.mpr ⟨i, List.mem_range.mpr ?_, rfl⟩
  omega

/-- The state at a point is below the join of all points, which an
escaping body is entered with. -/
theorem le_joinList_allPoints {p : Prog} {b i : Nat}
    (hb : b < p.blocks.length) (hi : i ≤ (instrsOf p b).length) :
    (abstractStates p (b, i)).le
      (AState.joinList ((allPoints p).map (abstractStates p))) :=
  AState.le_joinList_of_mem
    (List.mem_map.mpr ⟨(b, i), mem_allPoints hb hi, rfl⟩)


/-! ## Helpers for preservation -/

theorem SilentExcept.subset {a : AState} {T T' : AVal} {aobj : AObj}
    (h : SilentExcept a T aobj) (hsub : ∀ t, T' t → T t) :
    SilentExcept a T' aobj :=
  fun t ht => h t (hsub t ht)

theorem SilentCapable.subset {a : AState} {T T' : AVal}
    (h : SilentCapable a T) (hsub : ∀ t, T' t → T t) :
    SilentCapable a T' :=
  fun t ht => h t (hsub t ht)

theorem AddressOnly.subset {T T' : AVal} (h : AddressOnly T)
    (hsub : ∀ t, T' t → T t) : AddressOnly T' :=
  fun t ht => h t (hsub t ht)

/-- A silent object token in a larger provenance state was silent
in a smaller nonempty one. -/
theorem tokenSilent_of_le {a a' : AState} {o : AObj}
    (hle : ∀ q, a.prov o q → a'.prov o q)
    (hne : ∃ q, a.prov o q) (h : TokenSilent a' (.obj o)) :
    TokenSilent a (.obj o) := by
  rcases h with hmust | hdis
  · refine Or.inl ⟨?_, fun hq => hmust.2.1 (hle _ hq),
      fun hq => hmust.2.2.1 (hle _ hq),
      fun hq => hmust.2.2.2.1 (hle _ hq),
      fun hq => hmust.2.2.2.2 (hle _ hq)⟩
    obtain ⟨q, hq⟩ := hne
    have hq' := hle q hq
    cases q with
    | none => exact absurd hq' hmust.2.1
    | event => exact Or.inl hq
    | context => exact Or.inr (Or.inl hq)
    | stored => exact Or.inr (Or.inr hq)
    | fresh => exact absurd hq' hmust.2.2.1
    | disabled => exact absurd hq' hmust.2.2.2.1
    | unknown => exact absurd hq' hmust.2.2.2.2
  · refine Or.inr ⟨?_, fun hq => hdis.2.1 (hle _ hq),
      fun hq => hdis.2.2.1 (hle _ hq),
      fun hq => hdis.2.2.2.1 (hle _ hq),
      fun hq => hdis.2.2.2.2.1 (hle _ hq),
      fun hq => hdis.2.2.2.2.2.1 (hle _ hq),
      fun hq => hdis.2.2.2.2.2.2 (hle _ hq)⟩
    obtain ⟨q, hq⟩ := hne
    have hq' := hle q hq
    cases q with
    | none => exact absurd hq' hdis.2.1
    | event => exact absurd hq' hdis.2.2.1
    | context => exact absurd hq' hdis.2.2.2.1
    | stored => exact absurd hq' hdis.2.2.2.2.1
    | fresh => exact absurd hq' hdis.2.2.2.2.2.1
    | disabled => exact hq
    | unknown => exact absurd hq' hdis.2.2.2.2.2.2

/-- A holder in a smaller abstract state is a holder in a larger
one, with at least its tokens. -/
theorem Holder.mono_state {p : Prog} {R : Nat → AObj → Prop}
    {s : CState} {a a' : AState} (hle : a.le a') {w : CVal} {T : AVal}
    (h : Holder p R s a w T) :
    ∃ T', Holder p R s a' w T' ∧ ∀ t, T t → T' t := by
  cases h with
  | env hdefs hok => exact ⟨a'.vals _, .env hdefs hok, fun t ht => hle.1 _ t ht⟩
  | cell hR hpath hcell hload =>
    exact ⟨a'.cells _, .cell hR hpath hcell hload,
      fun t ht => hle.2.1 _ t ht⟩
  | frame hf hdefs hok =>
    exact ⟨_, .frame hf hdefs hok, fun t ht => ht⟩
  | defer hd hdefs hroot =>
    exact ⟨_, .defer hd hdefs hroot, fun t ht => ht⟩
  | snap hdefs hm henv hdefs' hroot =>
    exact ⟨_, .snap hdefs hm henv hdefs' hroot, fun t ht => ht⟩

theorem PathCorr.length_eq {iv : Nat → Nat} {path : List CSel}
    {path' : List Sel} (h : PathCorr iv path path') :
    path.length = path'.length := by
  induction h <;> simp_all

theorem PathCorr.append_fld {iv : Nat → Nat} {path : List CSel}
    {path' : List Sel} {k : Nat} (h : PathCorr iv path path') :
    PathCorr iv (path ++ [.f k]) (path' ++ [.fld k]) := by
  induction h with
  | nil => exact .fld .nil
  | fld _ ih => exact .fld ih
  | elemConst _ ih => exact .elemConst ih
  | elemOnce _ ih => exact .elemOnce ih
  | elemMany _ ih => exact .elemMany ih

theorem PathCorr.append_elem {iv : Nat → Nat} {path : List CSel}
    {path' : List Sel} {ix : Ix} {k : Nat}
    (h : PathCorr iv path path')
    (hk : ix = .const k ∨ (∃ j, ix = .once j ∧ k = iv j) ∨ ix = .many) :
    PathCorr iv (path ++ [.e k]) (path' ++ [.elem ix]) := by
  induction h with
  | nil =>
    rcases hk with rfl | ⟨j, rfl, rfl⟩ | rfl
    · exact .elemConst .nil
    · exact .elemOnce .nil
    · exact .elemMany .nil
  | fld _ ih => exact .fld ih
  | elemConst _ ih => exact .elemConst ih
  | elemOnce _ ih => exact .elemOnce ih
  | elemMany _ ih => exact .elemMany ih

/-- An exact abstract path names one concrete path. -/
theorem PathCorr.exact_unique {iv : Nat → Nat} {path path₁ : List CSel}
    {path' : List Sel} (h : PathCorr iv path path')
    (h₁ : PathCorr iv path₁ path') (hexact : exactPath path' = true) :
    path = path₁ := by
  induction h generalizing path₁ with
  | nil => cases h₁; rfl
  | fld h ih =>
    cases h₁ with
    | fld h₁ =>
      have := ih h₁ (by simpa [exactPath] using hexact)
      simp [this]
  | elemConst h ih =>
    cases h₁ with
    | elemConst h₁ =>
      have := ih h₁ (by simpa [exactPath] using hexact)
      simp [this]
  | elemOnce h ih =>
    cases h₁ with
    | elemOnce h₁ =>
      have := ih h₁ (by simpa [exactPath] using hexact)
      simp [this]
  | elemMany h ih =>
    simp [exactPath] at hexact

/-- The place of an address, and its root's form. -/
theorem place_root_op {p : Prog} {a r : Nat} {path : List Sel}
    (h : p.place a = some ⟨r, path⟩) :
    ∃ known, p.ops[r]? = some (.root known) := by
  have key : ∀ (f a r : Nat) (path : List Sel),
      p.placeOf f a = some ⟨r, path⟩ →
      ∃ known, p.ops[r]? = some (.root known) := by
    intro f
    induction f with
    | zero => intro a r path h; simp [Prog.placeOf] at h
    | succ f ih =>
      intro a r path h
      unfold Prog.placeOf at h
      cases hop : p.ops[a]? with
      | none => simp [hop] at h
      | some op =>
        cases op with
        | root known =>
          simp only [hop, Option.some.injEq] at h
          obtain ⟨rfl, -⟩ := h
          exact ⟨known, hop⟩
        | fieldAddr b k =>
          simp only [hop, Option.map_eq_some_iff] at h
          obtain ⟨⟨r', path'⟩, hb, hEq⟩ := h
          have hr : r' = r := congrArg Place.root hEq
          rw [← hr]
          exact ih b r' path' hb
        | indexAddr b ix =>
          simp only [hop, Option.map_eq_some_iff] at h
          obtain ⟨⟨r', path'⟩, hb, hEq⟩ := h
          have hr : r' = r := congrArg Place.root hEq
          rw [← hr]
          exact ih b r' path' hb
        | _ => simp [hop] at h
  exact key p.ops.length a r path h

theorem placeOf_mono {p : Prog} : ∀ {f f' a : Nat} {place : Place},
    f ≤ f' → p.placeOf f a = some place → p.placeOf f' a = some place := by
  intro f
  induction f with
  | zero => intro f' a place _ h; simp [Prog.placeOf] at h
  | succ f ih =>
    intro f' a place hle h
    cases f' with
    | zero => omega
    | succ f' =>
      rw [Prog.placeOf] at h ⊢
      cases hop : p.ops[a]? with
      | none => simp [hop] at h
      | some op =>
        cases op with
        | root known => simp only [hop] at h ⊢; exact h
        | fieldAddr b k =>
          simp only [hop, Option.map_eq_some_iff] at h ⊢
          obtain ⟨place', hb, hEq⟩ := h
          exact ⟨place', ih (by omega) hb, hEq⟩
        | indexAddr b ix =>
          simp only [hop, Option.map_eq_some_iff] at h ⊢
          obtain ⟨place', hb, hEq⟩ := h
          exact ⟨place', ih (by omega) hb, hEq⟩
        | _ => simp [hop] at h

/-- What an address evaluation names, where the address names a
place, as a store or load address of a well-formed program does:
the place's root holding the instance, and the concrete path. -/
theorem EvalAddr.place_of_place {p : Prog} {s : CState} {a : Nat}
    {c : CCell} {r : Nat} {path : List Sel} (h : EvalAddr p s a c)
    (hplace : p.place a = some ⟨r, path⟩) :
    ∃ known, p.ops[r]? = some (.root known) ∧ s.defs r ∧
      s.env r = .addr c.1 [] ∧ PathCorr s.iv c.2 path := by
  induction h generalizing r path with
  | root hroot hdefs henv =>
    rename_i r₀ inst
    have hr : r₀ = r ∧ path = [] := by
      unfold Prog.place at hplace
      cases hlen : p.ops.length with
      | zero => rw [hlen, Prog.placeOf] at hplace; simp at hplace
      | succ f =>
        rw [hlen, Prog.placeOf] at hplace
        rcases hroot with h | h <;> rw [h] at hplace
        · cases Option.some.inj hplace
          exact ⟨rfl, rfl⟩
        · cases Option.some.inj hplace
          exact ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := hr
    rcases hroot with h | h
    · exact ⟨true, h, hdefs, henv, .nil⟩
    · exact ⟨false, h, hdefs, henv, .nil⟩
  | fieldAddr hop _ ih =>
    rename_i b k inst path₀ heval
    have hplace' : ∃ path', p.place b = some ⟨r, path'⟩ ∧
        path = path' ++ [.fld k] := by
      unfold Prog.place at hplace
      cases hlen : p.ops.length with
      | zero => rw [hlen, Prog.placeOf] at hplace; simp at hplace
      | succ f =>
        rw [hlen, Prog.placeOf] at hplace
        simp only [hop, Option.map_eq_some_iff] at hplace
        obtain ⟨⟨r', path'⟩, hb, hEq⟩ := hplace
        have hr : r' = r := congrArg Place.root hEq
        have hpath : path = path' ++ [.fld k] :=
          (congrArg Place.path hEq).symm
        refine ⟨path', ?_, hpath⟩
        unfold Prog.place
        rw [hlen]
        exact placeOf_mono (by omega) (hr ▸ hb)
    obtain ⟨path', hb, rfl⟩ := hplace'
    obtain ⟨known, hroot, hdefs, henv, hcorr⟩ := ih hb
    exact ⟨known, hroot, hdefs, henv, hcorr.append_fld⟩
  | indexConst hop _ ih =>
    rename_i b k inst path₀ heval
    have hplace' : ∃ path', p.place b = some ⟨r, path'⟩ ∧
        path = path' ++ [.elem (.const k)] := by
      unfold Prog.place at hplace
      cases hlen : p.ops.length with
      | zero => rw [hlen, Prog.placeOf] at hplace; simp at hplace
      | succ f =>
        rw [hlen, Prog.placeOf] at hplace
        simp only [hop, Option.map_eq_some_iff] at hplace
        obtain ⟨⟨r', path'⟩, hb, hEq⟩ := hplace
        have hr : r' = r := congrArg Place.root hEq
        have hpath : path = path' ++ [.elem (.const k)] :=
          (congrArg Place.path hEq).symm
        refine ⟨path', ?_, hpath⟩
        unfold Prog.place
        rw [hlen]
        exact placeOf_mono (by omega) (hr ▸ hb)
    obtain ⟨path', hb, rfl⟩ := hplace'
    obtain ⟨known, hroot, hdefs, henv, hcorr⟩ := ih hb
    exact ⟨known, hroot, hdefs, henv,
      hcorr.append_elem (Or.inl rfl)⟩
  | indexOnce hop _ ih =>
    rename_i b j inst path₀ heval
    have hplace' : ∃ path', p.place b = some ⟨r, path'⟩ ∧
        path = path' ++ [.elem (.once j)] := by
      unfold Prog.place at hplace
      cases hlen : p.ops.length with
      | zero => rw [hlen, Prog.placeOf] at hplace; simp at hplace
      | succ f =>
        rw [hlen, Prog.placeOf] at hplace
        simp only [hop, Option.map_eq_some_iff] at hplace
        obtain ⟨⟨r', path'⟩, hb, hEq⟩ := hplace
        have hr : r' = r := congrArg Place.root hEq
        have hpath : path = path' ++ [.elem (.once j)] :=
          (congrArg Place.path hEq).symm
        refine ⟨path', ?_, hpath⟩
        unfold Prog.place
        rw [hlen]
        exact placeOf_mono (by omega) (hr ▸ hb)
    obtain ⟨path', hb, rfl⟩ := hplace'
    obtain ⟨known, hroot, hdefs, henv, hcorr⟩ := ih hb
    exact ⟨known, hroot, hdefs, henv,
      hcorr.append_elem (Or.inr (Or.inl ⟨j, rfl, rfl⟩))⟩
  | indexMany hop _ ih =>
    rename_i b k inst path₀ heval
    have hplace' : ∃ path', p.place b = some ⟨r, path'⟩ ∧
        path = path' ++ [.elem .many] := by
      unfold Prog.place at hplace
      cases hlen : p.ops.length with
      | zero => rw [hlen, Prog.placeOf] at hplace; simp at hplace
      | succ f =>
        rw [hlen, Prog.placeOf] at hplace
        simp only [hop, Option.map_eq_some_iff] at hplace
        obtain ⟨⟨r', path'⟩, hb, hEq⟩ := hplace
        have hr : r' = r := congrArg Place.root hEq
        have hpath : path = path' ++ [.elem .many] :=
          (congrArg Place.path hEq).symm
        refine ⟨path', ?_, hpath⟩
        unfold Prog.place
        rw [hlen]
        exact placeOf_mono (by omega) (hr ▸ hb)
    obtain ⟨path', hb, rfl⟩ := hplace'
    obtain ⟨known, hroot, hdefs, henv, hcorr⟩ := ih hb
    exact ⟨known, hroot, hdefs, henv,
      hcorr.append_elem (Or.inr (Or.inr rfl))⟩

theorem mayAlias_symm {p : Prog} {o o' : AObj}
    (h : mayAlias p o o' = true) : mayAlias p o' o = true := by
  unfold mayAlias at h ⊢
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h ⊢
  refine ⟨⟨fun hEq => h.1.1 hEq.symm, h.1.2.symm⟩, ?_⟩
  rcases h.2 with h | h
  · exact Or.inr h
  · exact Or.inl h

theorem PathCorr.cons_inv {iv : Nat → Nat} {sel : CSel}
    {path : List CSel} {sel' : Sel} {path' : List Sel}
    (h : PathCorr iv (sel :: path) (sel' :: path')) :
    PathCorr iv path path' ∧ Sel.cover sel' sel' ≠ .none := by
  cases h with
  | fld h => exact ⟨h, by simp [Sel.cover, Sel.coverWith]⟩
  | elemConst h =>
    exact ⟨h, by simp [Sel.cover, Sel.coverWith, Ix.cover]⟩
  | elemOnce h =>
    exact ⟨h, by simp [Sel.cover, Sel.coverWith, Ix.cover]⟩
  | elemMany h =>
    exact ⟨h, by simp [Sel.cover, Sel.coverWith, Ix.cover]⟩

theorem PathCorr.head_cases {iv : Nat → Nat} {sel : CSel}
    {path : List CSel} {sel' : Sel} {path' : List Sel}
    (h : PathCorr iv (sel :: path) (sel' :: path')) :
    (∃ k, sel = .f k ∧ sel' = .fld k) ∨
    (∃ k, sel = .e k ∧ sel' = .elem (.const k)) ∨
    (∃ j, sel = .e (iv j) ∧ sel' = .elem (.once j)) ∨
    (∃ k, sel = .e k ∧ sel' = .elem .many) := by
  cases h with
  | fld _ => exact Or.inl ⟨_, rfl, rfl⟩
  | elemConst _ => exact Or.inr (Or.inl ⟨_, rfl, rfl⟩)
  | elemOnce _ => exact Or.inr (Or.inr (Or.inl ⟨_, rfl, rfl⟩))
  | elemMany _ => exact Or.inr (Or.inr (Or.inr ⟨_, rfl, rfl⟩))

theorem PathCorr.head_cover_ne_none {iv : Nat → Nat} {sel : CSel}
    {path : List CSel} {sel₁ sel₂ : Sel} {path₁ path₂ : List Sel}
    (h₁ : PathCorr iv (sel :: path) (sel₁ :: path₁))
    (h₂ : PathCorr iv (sel :: path) (sel₂ :: path₂)) :
    Sel.cover sel₁ sel₂ ≠ .none := by
  rcases h₁.head_cases with
    ⟨k, hsel, rfl⟩ | ⟨k, hsel, rfl⟩ | ⟨j, hsel, rfl⟩ | ⟨k, hsel, rfl⟩ <;>
  rcases h₂.head_cases with
    ⟨k', hsel', rfl⟩ | ⟨k', hsel', rfl⟩ | ⟨j', hsel', rfl⟩ |
    ⟨k', hsel', rfl⟩
  · have : k = k' := by
      have h := hsel.symm.trans hsel'
      cases h
      rfl
    subst this
    simp [Sel.cover, Sel.coverWith]
  · rw [hsel] at hsel'; cases hsel'
  · rw [hsel] at hsel'; cases hsel'
  · rw [hsel] at hsel'; cases hsel'
  · rw [hsel] at hsel'; cases hsel'
  · have : k = k' := by
      have h := hsel.symm.trans hsel'
      cases h
      rfl
    subst this
    simp [Sel.cover, Sel.coverWith, Ix.cover]
  · simp [Sel.cover, Sel.coverWith, Ix.cover]
  · simp [Sel.cover, Sel.coverWith, Ix.cover]
  · rw [hsel] at hsel'; cases hsel'
  · simp [Sel.cover, Sel.coverWith, Ix.cover]
  · simp only [Sel.cover, Sel.coverWith, Ix.cover]
    split <;> simp
  · simp [Sel.cover, Sel.coverWith, Ix.cover]
  · rw [hsel] at hsel'; cases hsel'
  · simp [Sel.cover, Sel.coverWith, Ix.cover]
  · simp [Sel.cover, Sel.coverWith, Ix.cover]
  · simp [Sel.cover, Sel.coverWith, Ix.cover]

/-- A store to a cell covers a cell of a may-alias object at a
corresponding path, and its own cell. -/
theorem cellCover_of_pathCorr {p : Prog} {iv : Nat → Nat}
    {c q : ACell} {path : List CSel}
    (hc : PathCorr iv path c.path) (hq : PathCorr iv path q.path)
    (halias : c.obj = q.obj ∨ mayAlias p c.obj q.obj = true) :
    cellCover p c q ≠ .none := by
  have hsel : ∀ ab ∈ List.zip c.path q.path,
      Sel.cover ab.1 ab.2 ≠ .none := by
    have key : ∀ {path : List CSel} {path₁ path₂ : List Sel},
        PathCorr iv path path₁ → PathCorr iv path path₂ →
        ∀ ab ∈ List.zip path₁ path₂, Sel.cover ab.1 ab.2 ≠ .none := by
      intro path path₁
      induction path₁ generalizing path with
      | nil =>
        intro path₂ h₁ h₂ ab hab
        simp at hab
      | cons sel₁ path₁ ih =>
        intro path₂ h₁ h₂ ab hab
        cases path with
        | nil => cases h₁
        | cons sel path =>
          cases path₂ with
          | nil => cases h₂
          | cons sel₂ path₂ =>
            obtain ⟨h₁', -⟩ := h₁.cons_inv
            obtain ⟨h₂', -⟩ := h₂.cons_inv
            simp only [List.zip_cons_cons, List.mem_cons] at hab
            rcases hab with rfl | hab
            · exact h₁.head_cover_ne_none h₂
            · exact ih h₁' h₂' ab hab
    exact key hc hq
  have hfold : ∀ (l : List (Sel × Sel)) (acc : Cover), acc ≠ .none →
      (∀ ab ∈ l, Sel.cover ab.1 ab.2 ≠ .none) →
      l.foldl (fun c ab => c.meet (Sel.coverWith Ix.cover ab.1 ab.2))
        acc ≠ .none := by
    intro l
    induction l with
    | nil => intro acc hacc _; exact hacc
    | cons ab l ih =>
      intro acc hacc hl
      simp only [List.foldl_cons]
      apply ih
      · have hab := hl ab (by simp)
        cases acc <;> cases hsel' : Sel.cover ab.1 ab.2 <;>
          simp_all [Cover.meet]
      · intro ab' hab'
        exact hl ab' (List.mem_cons_of_mem ab hab')
  have hcover : Place.cover ⟨0, c.path⟩ ⟨0, q.path⟩ ≠ .none := by
    unfold Place.cover Place.coverWith
    have hlen : c.path.length = q.path.length := by
      rw [← hc.length_eq, ← hq.length_eq]
    simp only [hlen, Nat.lt_irrefl, or_false, if_false]
    exact hfold _ _ (by simp) hsel
  unfold cellCover
  rcases halias with halias | halias
  · simp only [halias, if_true]
    exact hcover
  · have hne : c.obj ≠ q.obj := by
      intro hEq
      unfold mayAlias at halias
      simp [hEq] at halias
    simp only [hne, if_false, halias, if_true]
    simp [hcover]


theorem AState.setVal_vals_ne {s : AState} {x y : Nat} (h : y ≠ x)
    (v : AVal) : (s.setVal x v).vals y = s.vals y := by
  unfold AState.setVal
  simp [h]

theorem AState.setVal_cells {s : AState} {x : Nat} (v : AVal) :
    (s.setVal x v).cells = s.cells := rfl

theorem AState.setVal_prov {s : AState} {x : Nat} (v : AVal) :
    (s.setVal x v).prov = s.prov := rfl

theorem AState.setVal_defs {s : AState} {x y : Nat} (v : AVal) :
    (s.setVal x v).defs y ↔ s.defs y ∨ y = x := by
  unfold AState.setVal
  simp

theorem AState.joinProv_vals {s : AState} {o : AObj} (ps : ProvSet) :
    (s.joinProv o ps).vals = s.vals := rfl

theorem AState.joinProv_cells {s : AState} {o : AObj} (ps : ProvSet) :
    (s.joinProv o ps).cells = s.cells := rfl

theorem AState.joinProv_defs {s : AState} {o : AObj} {y : Nat}
    (ps : ProvSet) : (s.joinProv o ps).defs y ↔ s.defs y := Iff.rfl

theorem havoc_vals {p : Prog} {s : AState} : (havoc p s).vals = s.vals :=
  rfl

theorem havoc_defs {p : Prog} {s : AState} : (havoc p s).defs = s.defs :=
  rfl

theorem havoc_cells_cases {p : Prog} {s : AState} {q : ACell}
    {t : Token} (h : (havoc p s).cells q t) :
    s.cells q t ∨ (((∃ c, ReachTok p s (.addr c) ∧
      (q.obj = c.obj ∨ mayAlias p c.obj q.obj = true)) ∨
      ReachTok p s .unknown) ∧ t = .unknown) := h

theorem havoc_prov_cases {p : Prog} {s : AState} {o : AObj}
    {q : Provenance} (h : (havoc p s).prov o q) :
    s.prov o q ∨ (((∃ o', ReachTok p s (.obj o') ∧
      (o' = o ∨ mayAlias p o' o = true)) ∨ ReachTok p s .unknown) ∧
      q = .unknown) := h

theorem storeTokens_vals {p : Prog} {s : AState} {a : Nat} (v : AVal) :
    (storeTokens p s a v).vals = s.vals := by
  unfold storeTokens
  cases strongStore p a <;> rfl

theorem storeTokens_prov {p : Prog} {s : AState} {a : Nat} (v : AVal) :
    (storeTokens p s a v).prov = s.prov := by
  unfold storeTokens
  cases strongStore p a <;> rfl

theorem storeTokens_defs {p : Prog} {s : AState} {a : Nat} (v : AVal) :
    (storeTokens p s a v).defs = s.defs := by
  unfold storeTokens
  cases strongStore p a <;> rfl

theorem storeTokens_cells_cases {p : Prog} {s : AState} {a : Nat}
    {v : AVal} {q : ACell} {t : Token}
    (h : (storeTokens p s a v).cells q t) :
    s.cells q t ∨ v t := by
  unfold storeTokens at h
  cases hstrong : strongStore p a with
  | none =>
    simp only [hstrong] at h
    rcases h with h | ⟨-, -, -, hv⟩ | ⟨-, hv⟩
    · exact Or.inl h
    · exact Or.inr hv
    · exact Or.inr hv
  | some c =>
    simp only [hstrong] at h
    by_cases hq : q = c ∧ ∀ t, s.vals a t ↔ t = .addr c
    · rw [if_pos hq] at h
      exact Or.inr h
    · rw [if_neg hq] at h
      rcases h with h | ⟨-, -, -, hv⟩ | ⟨-, hv⟩
      · exact Or.inl h
      · exact Or.inr hv
      · exact Or.inr hv

theorem storeTokens_cells_of_ne {p : Prog} {s : AState} {a : Nat}
    {v : AVal} {q : ACell} {t : Token}
    (hstrong : ∀ c, strongStore p a = some c → q ≠ c)
    (h : s.cells q t) : (storeTokens p s a v).cells q t := by
  unfold storeTokens
  cases hs : strongStore p a with
  | none => exact Or.inl h
  | some c =>
    have hq : ¬ (q = c ∧ ∀ t, s.vals a t ↔ t = .addr c) :=
      fun hqc => hstrong c hs hqc.1
    simp only [hs, if_neg hq]
    exact Or.inl h

theorem loadTokens_cases {s : AState} {v : AVal} {t : Token}
    (h : loadTokens s v t) :
    (∃ c, v (.addr c) ∧ s.cells c t) ∨
    ((v .unknown ∨ v .nil) ∧ t = .unknown) := h

/-- A transfer keeps every defined id defined, and defines only
its own id and a func literal's parameter. -/
theorem transfer_defs_cases {p : Prog} {s : AState} {x y : Nat}
    (h : (transfer p s x).defs y) :
    s.defs y ∨ y = x ∨
    (∃ param arg, p.ops[x]? = some (.litCall param arg) ∧ y = param) := by
  unfold transfer at h
  cases hop : p.ops[x]? with
  | none => exact Or.inl (by simpa [hop] using h)
  | some op =>
    cases op with
    | unknown =>
      simp only [hop, AState.setCtx, AState.setVal] at h
      rcases h with h | rfl
      · exact Or.inl h
      · exact Or.inr (Or.inl rfl)
    | nilConst =>
      simp only [hop, AState.setVal] at h
      rcases h with h | rfl
      · exact Or.inl h
      · exact Or.inr (Or.inl rfl)
    | call ei recv fresh =>
      cases hcat : catalog[ei]? with
      | none =>
        simp only [hop, hcat, AState.setVal] at h
        rcases h with h | rfl
        · exact Or.inl h
        · exact Or.inr (Or.inl rfl)
      | some e =>
        simp only [hop, hcat] at h
        unfold callTransfer at h
        cases recv with
        | none =>
          cases he : e.recv with
          | none =>
            by_cases hmk : makesObject e = true
            · simp only [he, hmk, if_true] at h
              rcases h with h | rfl
              · exact Or.inl h
              · exact Or.inr (Or.inl rfl)
            · by_cases hres : e.result = .none
              · simp only [he, hmk, Bool.false_eq_true, if_false, hres,
                  if_true, AState.setVal] at h
                rcases h with h | rfl
                · exact Or.inl h
                · exact Or.inr (Or.inl rfl)
              · simp only [he, hmk, Bool.false_eq_true, if_false, hres,
                  if_false, AState.setVal] at h
                rcases h with h | rfl
                · exact Or.inl h
                · exact Or.inr (Or.inl rfl)
          | _ =>
            simp only [he, AState.setVal] at h
            rcases h with h | rfl
            · exact Or.inl h
            · exact Or.inr (Or.inl rfl)
        | some r =>
          cases heff : e.effect with
          | setsSlot b =>
            cases b <;>
              simp only [heff, AState.setVal, AState.joinProv] at h <;>
              rcases h with h | rfl
            all_goals
              first
                | exact Or.inl h
                | exact Or.inr (Or.inl rfl)
          | unrelated =>
            simp only [heff, AState.setVal] at h
            by_cases hres : e.result = .none <;>
              simp only [hres, if_true, if_false] at h <;>
              rcases h with h | rfl
            all_goals
              first
                | exact Or.inl h
                | exact Or.inr (Or.inl rfl)
          | _ =>
            simp only [heff, AState.setVal, AState.joinProv] at h
            rcases h with h | rfl
            · exact Or.inl h
            · exact Or.inr (Or.inl rfl)
    | litCall param arg =>
      simp only [hop] at h
      rcases h with h | rfl | rfl
      · exact Or.inl h
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨y, _, rfl, rfl⟩)
    | root known =>
      cases known with
      | true =>
        simp only [hop, AState.setVal] at h
        rcases h with h | rfl
        · exact Or.inl h
        · exact Or.inr (Or.inl rfl)
      | false =>
        simp only [hop] at h
        rcases h with h | rfl
        · exact Or.inl h
        · exact Or.inr (Or.inl rfl)
    | store a v =>
      simp only [hop] at h
      rcases h with h | rfl
      · exact Or.inl ((storeTokens_defs (p := p) (a := a) (s.vals v)) ▸ h)
      · exact Or.inr (Or.inl rfl)
    | load a =>
      simp only [hop, AState.setCtx, AState.setVal] at h
      rcases h with h | rfl
      · exact Or.inl h
      · exact Or.inr (Or.inl rfl)
    | mkClosure e =>
      simp only [hop, AState.setVal] at h
      rcases h with h | rfl
      · exact Or.inl h
      · exact Or.inr (Or.inl rfl)
    | _ =>
      simp only [hop] at h
      rcases h with h | rfl
      · exact Or.inl h
      · exact Or.inr (Or.inl rfl)

theorem transfer_defs_of {p : Prog} {s : AState} {x y : Nat}
    (h : s.defs y) : (transfer p s x).defs y := by
  unfold transfer
  cases hop : p.ops[x]? with
  | none => exact h
  | some op =>
    cases op with
    | unknown =>
      simp only [hop, AState.setCtx, AState.setVal]
      exact Or.inl h
    | nilConst =>
      simp only [hop, AState.setVal]
      exact Or.inl h
    | call ei recv fresh =>
      cases hcat : catalog[ei]? with
      | none =>
        simp only [hop, hcat, AState.setVal]
        exact Or.inl h
      | some e =>
        simp only [hop, hcat]
        unfold callTransfer
        cases recv with
        | none =>
          cases he : e.recv with
          | none =>
            by_cases hmk : makesObject e = true
            · simp only [he, hmk, if_true]
              exact Or.inl h
            · by_cases hres : e.result = .none
              · simp only [he, hmk, Bool.false_eq_true, if_false, hres,
                  if_true, AState.setVal]
                exact Or.inl h
              · simp only [he, hmk, Bool.false_eq_true, if_false, hres,
                  if_false, AState.setVal]
                exact Or.inl h
          | _ =>
            simp only [he, AState.setVal]
            exact Or.inl h
        | some r =>
          cases heff : e.effect with
          | setsSlot b =>
            cases b <;>
              simp only [heff, AState.setVal, AState.joinProv] <;>
              exact Or.inl h
          | unrelated =>
            simp only [heff, AState.setVal]
            by_cases hres : e.result = .none <;>
              simp only [hres, if_true, if_false] <;>
              exact Or.inl h
          | _ =>
            simp only [heff, AState.setVal, AState.joinProv]
            exact Or.inl h
    | litCall param arg =>
      simp only [hop]
      exact Or.inl h
    | root known =>
      cases known with
      | true =>
        simp only [hop, AState.setVal]
        exact Or.inl h
      | false =>
        simp only [hop]
        exact Or.inl h
    | store a v =>
      simp only [hop]
      exact Or.inl ((storeTokens_defs (p := p) (a := a) (s.vals v)).symm ▸ h)
    | load a =>
      simp only [hop, AState.setCtx, AState.setVal]
      exact Or.inl h
    | mkClosure e =>
      simp only [hop, AState.setVal]
      exact Or.inl h
    | _ =>
      simp only [hop]
      exact Or.inl h

/-- A transfer changes no value but its own id's and a func
literal's parameter's. -/
theorem transfer_vals_ne {p : Prog} {s : AState} {x y : Nat}
    (hyx : y ≠ x)
    (hyparam : ∀ param arg, p.ops[x]? = some (.litCall param arg) →
      y ≠ param) :
    (transfer p s x).vals y = s.vals y := by
  unfold transfer
  cases hop : p.ops[x]? with
  | none => rfl
  | some op =>
    cases op with
    | unknown =>
      simp only [hop, AState.setCtx]
      exact AState.setVal_vals_ne hyx _
    | nilConst =>
      simp only [hop]
      exact AState.setVal_vals_ne hyx _
    | call ei recv fresh =>
      cases hcat : catalog[ei]? with
      | none =>
        simp only [hop, hcat]
        exact AState.setVal_vals_ne hyx _
      | some e =>
        simp only [hop, hcat]
        unfold callTransfer
        cases recv with
        | none =>
          cases he : e.recv with
          | none =>
            by_cases hmk : makesObject e = true
            · simp only [he, hmk, if_true]
              rw [AState.setVal_vals_ne hyx, AState.joinProv_vals]
            · by_cases hres : e.result = .none
              · simp only [he, hmk, Bool.false_eq_true, if_false, hres,
                  if_true]
                exact AState.setVal_vals_ne hyx _
              · simp only [he, hmk, Bool.false_eq_true, if_false, hres,
                  if_false]
                exact AState.setVal_vals_ne hyx _
          | _ =>
            simp only [he]
            rw [AState.setVal_vals_ne hyx, havoc_vals]
        | some r =>
          cases heff : e.effect with
          | setsSlot b =>
            cases b <;>
              simp only [heff, AState.joinProv] <;>
              rw [AState.setVal_vals_ne hyx]
          | unrelated =>
            simp only [heff]
            by_cases hres : e.result = .none <;>
              simp only [hres, if_true, if_false] <;>
              rw [AState.setVal_vals_ne hyx]
          | _ =>
            simp only [heff, AState.joinProv]
            rw [AState.setVal_vals_ne hyx]
    | litCall param arg =>
      simp only [hop]
      have hy : y ≠ param := hyparam param arg hop
      simp only [hy, if_false]
      exact AState.setVal_vals_ne hyx _
    | root known =>
      cases known with
      | true =>
        simp only [hop]
        exact AState.setVal_vals_ne hyx _
      | false => rfl
    | store a v =>
      simp only [hop]
      exact congrFun (storeTokens_vals _) y
    | load a =>
      simp only [hop, AState.setCtx]
      exact AState.setVal_vals_ne hyx _
    | mkClosure e =>
      simp only [hop]
      exact AState.setVal_vals_ne hyx _
    | _ => rfl


/-! ## The invariant at the entry -/

def Inv.initial {p : Prog} {s : CState} (hwf : p.wf = true)
    (hs : CInitial p s) : Inv p s := by
  obtain ⟨hblk, hidx, -, hframes, hdefers, hroot, hdefs⟩ := hs
  have hpt : (s.blk, s.idx) = (0, 0) := by rw [hblk, hidx]
  have hclosed := closed_abstractStates p (0, 0)
  have hinitial := initial_le_abstractStates p
  have hcellUnknown : ∀ r path, (abstractStates p (0, 0)).cells
      ⟨.unknown r (.other 0), path⟩ .unknown :=
    fun r path => hinitial.2.1 _ _ ⟨rfl, rfl⟩
  have hprovUnknown : ∀ r, ∃ q, (abstractStates p (0, 0)).prov
      (.unknown r (.other 0)) q :=
    fun r => ⟨.unknown, hinitial.2.2.1 _ _ (Or.inl ⟨rfl, rfl⟩)⟩
  refine
    { R := initialRel p s
      ghost := ⟨fun _ => False, fun _ => 0, fun _ => 0,
        fun _ => none, fun _ => 0⟩
      a := abstractStates p (0, 0)
      alpha := ?_
      alphaPoint := Or.inl (by rw [hpt])
      a_le := Or.inl (by rw [hpt]; exact AState.le_refl _)
      aClosed := closed_abstractStates p (0, 0)
      pointValid := ?_
      aliasComplete := ?_
      unknownUnique := ?_
      unknownOrigin := ?_
      siteOrigin := ?_
      rootRel := ?_
      defsOperandOK := ?_
      defsShape := ?_
      defsOrigin := ?_
      snapShape := ?_
      deferShape := ?_
      frameVals := ?_
      framePersist := ?_
      frameOriginValid := ?_
      topBody := ?_
      stackBody := ?_
      execBefore := fun _ h => h.elim
      allocExec := ?_
      latestRel := fun _ _ h => by simp at h
      uniqueAddrHolder := ?_
      strongStoreUnique := ?_
      exceptionLatest := ?_
      chainLatest := ?_
      provAll := ?_
      funcRegion := ?_
      frameRegion := fun f hf => by rw [hframes] at hf; cases hf
      provNonempty := ?_
      provTokens := ?_
      provPoint := ?_
      holderFine := ?_
      holderFineCurrent := ?_
      exceptionLatestCurrent := ?_
      valsCurrentToken := ?_
      alphaCellsToken := ?_
      holderFine2 := ?_
      exceptionLatest2 := ?_
      holderReach := ?_
      rootHolderDefs := ?_ }
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v hv
      have hop : p.ops[v]? = some (.root false) := hdefs v hv
      obtain ⟨-, inst, henv⟩ := hroot v hop
      refine ⟨.addr ⟨.unknown v (.other 0), []⟩, ?_, ?_⟩
      · rw [henv]
        exact ⟨⟨v, hop, henv, rfl⟩, PathCorr.nil⟩
      · apply hclosed.1
        show derivedVals p (abstractStates p (0, 0)) v _
        unfold derivedVals
        simp only [hop]
    · intro v hv
      have hop : p.ops[v]? = some (.root false) := hdefs v hv
      apply hclosed.2.2.2.2
      show derivedDefs p (abstractStates p (0, 0)) v
      unfold derivedDefs
      simp only [hop]
    · intro w T hholder hsilent o aobj hw _ _
      cases hholder with
      | env hdefsv _ =>
        have hop := hdefs _ hdefsv
        obtain ⟨-, inst, henv⟩ := hroot _ hop
        rw [henv] at hw
        cases hw
      | cell hR _ _ hload =>
        obtain ⟨r, known, hop, hdefsr, henv, -, hobj⟩ := hload
        obtain ⟨r', -, -, hEq⟩ := hR
        have hunk := hinitial.2.1 _ Token.unknown
          ⟨by rw [hEq]; rfl, rfl⟩
        have hsil := hsilent Token.unknown hunk
        cases hsil
      | frame hf _ _ => rw [hframes] at hf; cases hf
      | defer hd _ _ => rw [hdefers] at hd; cases hd
      | snap hdefsm hm _ _ _ =>
        have hop := hdefs _ hdefsm
        rw [hop] at hm
        cases hm
    · intro w T hholder haddr inst path hw
      cases hholder with
      | env hdefsv hok =>
        rename_i v
        have hop := hdefs v hdefsv
        obtain ⟨-, inst₀, henv⟩ := hroot v hop
        rw [henv] at hw
        obtain ⟨rfl, rfl⟩ : inst = inst₀ ∧ path = [] := by
          injection hw with h1 h2
          exact ⟨h1.symm, h2.symm⟩
        refine ⟨.unknown v (.other 0), [], ?_, ?_, ?_, ?_⟩
        · apply hclosed.1
          show derivedVals p (abstractStates p (0, 0)) v _
          unfold derivedVals
          simp only [hop]
        · rw [henv]
          exact ⟨⟨v, hop, henv, rfl⟩, PathCorr.nil⟩
        · intro u _
          exact ⟨.unknown, by cases u <;> trivial,
            hcellUnknown v []⟩
        · intro _
          exact Or.inr (hcellUnknown v [])
      | cell hR _ _ hload =>
        obtain ⟨r, known, hop, hdefsr, henv, -, hobj⟩ := hload
        obtain ⟨r', -, -, hEq⟩ := hR
        have hunk := hinitial.2.1 _ Token.unknown
          ⟨by rw [hEq]; rfl, rfl⟩
        obtain ⟨c, hc⟩ := haddr Token.unknown hunk
        cases hc
      | frame hf _ _ => rw [hframes] at hf; cases hf
      | defer hd _ _ => rw [hdefers] at hd; cases hd
      | snap hdefsm hm _ _ _ =>
        have hop := hdefs _ hdefsm
        rw [hop] at hm
        cases hm
    · intro r known inst hop hdefsr henv hR path path' _
      have hop' : p.ops[r]? = some (.root false) := hdefs r hdefsr
      rw [hop'] at hop
      have hknown : known = false := by
        injection hop with h
        injection h with h
        exact h.symm
      subst hknown
      obtain ⟨r', -, -, hEq⟩ := hR
      have hr : r' = r := by
        unfold rootObj at hEq
        simp only [Bool.false_eq_true, if_false] at hEq
        injection hEq with h
        exact h.symm
      subst hr
      refine ⟨fun v _ => ⟨.unknown, by cases v <;> trivial, ?_⟩,
        fun _ => Or.inr ?_⟩ <;>
        · unfold rootObj
          simp only [Bool.false_eq_true, if_false]
          exact hcellUnknown r' path'
    · intro inst path o path' hR _ w T path₀ hholder hw
      obtain ⟨r, -, -, rfl⟩ := hR
      cases hholder with
      | env hdefsv hok =>
        rename_i v
        have hop := hdefs v hdefsv
        obtain ⟨-, inst₀, henv⟩ := hroot v hop
        rw [henv] at hw
        obtain ⟨rfl, rfl⟩ : inst = inst₀ ∧ path₀ = [] := by
          injection hw with h1 h2
          exact ⟨h1.symm, h2.symm⟩
        refine Or.inl ⟨.unknown v (.other 0), [], ?_,
          ⟨v, hop, henv, rfl⟩, ?_, ?_⟩
        · apply hclosed.1
          show derivedVals p (abstractStates p (0, 0)) v _
          unfold derivedVals
          simp only [hop]
        · intro u _
          exact ⟨.unknown, by cases u <;> trivial,
            hcellUnknown r path'⟩
        · intro _
          exact Or.inr (hcellUnknown r path')
      | cell hR' _ _ =>
        rename_i cc inst₁ path₁
        obtain ⟨r', -, -, hEq⟩ := hR'
        refine Or.inr ⟨?_, ?_, ?_⟩
        · exact hinitial.2.1 _ Token.unknown
            ⟨by rw [hEq]; rfl, rfl⟩
        · intro u _
          exact ⟨.unknown, by cases u <;> trivial,
            Or.inl (hcellUnknown r path')⟩
        · intro _
          exact Or.inr (Or.inl (hcellUnknown r path'))
      | frame hf _ _ => rw [hframes] at hf; cases hf
      | defer hd _ _ => rw [hdefers] at hd; cases hd
      | snap hdefsm hm _ _ _ =>
        have hop := hdefs _ hdefsm
        rw [hop] at hm
        cases hm
  · obtain ⟨blk, hb, -⟩ := Prog.wf_entry hwf
    rw [hblk, hidx]
    exact ⟨(List.getElem?_eq_some_iff.mp hb).1, Nat.zero_le _⟩
  · intro o a a' ha ha'
    obtain ⟨r, -, -, rfl⟩ := ha
    obtain ⟨r', -, -, rfl⟩ := ha'
    by_cases hrr : r = r'
    · exact Or.inl (by rw [hrr])
    · refine Or.inr ?_
      simp [mayAlias, hrr, AObj.isUnknown, objTy]
  · intro o o' origin ty ho ho'
    obtain ⟨r, -, henv, hEq⟩ := ho
    obtain ⟨r', -, henv', hEq'⟩ := ho'
    injection hEq with h1 h2
    injection hEq' with h1' h2'
    subst h1
    subst h1'
    rw [henv] at henv'
    injection henv' with h
  · intro o origin ty ho
    obtain ⟨r, hop, -, hEq⟩ := ho
    injection hEq with h1 h2
    subst h1
    exact ⟨h2, hop⟩
  · intro o x ho
    obtain ⟨r, -, -, hEq⟩ := ho
    cases hEq
  · intro r known inst hop hdefsr henv
    have hop' : p.ops[r]? = some (.root false) := hdefs r hdefsr
    rw [hop'] at hop
    have hknown : known = false := by
      injection hop with h
      injection h with h
      exact h.symm
    subst hknown
    exact ⟨r, hop', henv, by unfold rootObj; simp⟩
  · intro v hv
    have hop : p.ops[v]? = some (.root false) := hdefs v hv
    exact Or.inl (by unfold isDerivedOp; simp [hop])
  · intro v hv
    have hop : p.ops[v]? = some (.root false) := hdefs v hv
    refine ⟨fun b k h => ?_, fun b ix h => ?_⟩ <;> rw [hop] at h <;> cases h
  · intro v hv
    exact Or.inl ⟨false, hdefs v hv⟩
  · intro m e hm hdefsm
    have hop := hdefs m hdefsm
    rw [hop] at hm
    cases hm
  · intro d hd
    rw [hdefers] at hd
    cases hd
  · intro f hf
    rw [hframes] at hf
    cases hf
  · intro f hf
    rw [hframes] at hf
    cases hf
  · intro f hf
    rw [hframes] at hf
    cases hf
  · intro f rest hf
    rw [hframes] at hf
    cases hf
  · intro f g rest hf
    rw [hframes] at hf
    cases hf
  · intro x inst ho
    obtain ⟨r, -, -, hEq⟩ := ho
    cases hEq
  · intro a c _ w T w' T' hholder hholder' haddr haddr' inst path inst' path'
      hw hw' _ _ hval hval'
    cases hholder with
    | env hdefsv _ =>
      have hop := hdefs _ hdefsv
      obtain ⟨-, inst₀, henv⟩ := hroot _ hop
      rw [henv] at hw
      obtain ⟨rfl, -⟩ := by
        injection hw with h1 h2
      rw [henv] at hval
      unfold ValToken at hval
      obtain ⟨hR, -⟩ := hval
      obtain ⟨r, hopr, henvr, hEq⟩ := hR
      cases hholder' with
      | env hdefsv' _ =>
        have hop' := hdefs _ hdefsv'
        obtain ⟨-, inst₀', henv'⟩ := hroot _ hop'
        rw [henv'] at hw'
        obtain ⟨rfl, -⟩ := by
          injection hw' with h1 h2
        rw [henv'] at hval'
        unfold ValToken at hval'
        obtain ⟨hR', -⟩ := hval'
        obtain ⟨r'', -, henvr', hEq'⟩ := hR'
        rw [hEq] at hEq'
        injection hEq' with hr
        subst hr
        rw [henvr] at henvr'
        injection henvr' with h
        cases hw
        cases hw'
        exact h
      | cell hR' _ _ hload =>
        obtain ⟨r'', -, -, hEq'⟩ := hR'
        have hunk := hinitial.2.1 _ Token.unknown
          ⟨by rw [hEq']; rfl, rfl⟩
        obtain ⟨c', hc'⟩ := haddr' Token.unknown hunk
        cases hc'
      | frame hf _ _ => rw [hframes] at hf; cases hf
      | defer hd _ _ => rw [hdefers] at hd; cases hd
      | snap hdefsm hm _ _ _ =>
        have hop'' := hdefs _ hdefsm
        rw [hop''] at hm
        cases hm
    | cell hR _ _ hload =>
      obtain ⟨r', -, -, hEq⟩ := hR
      have hunk := hinitial.2.1 _ Token.unknown
        ⟨by rw [hEq]; rfl, rfl⟩
      obtain ⟨c', hc'⟩ := haddr Token.unknown hunk
      cases hc'
    | frame hf _ _ => rw [hframes] at hf; cases hf
    | defer hd _ _ => rw [hdefers] at hd; cases hd
    | snap hdefsm hm _ _ _ =>
      have hop := hdefs _ hdefsm
      rw [hop] at hm
      cases hm
  · intro _ c _ inst inst' hR hR'
    obtain ⟨r, -, henv, hEq⟩ := hR
    obtain ⟨r', -, henv', hEq'⟩ := hR'
    have hrr : r = r' := by
      rw [hEq] at hEq'
      injection hEq' with h1 _
    subst hrr
    rw [henv] at henv'
    injection henv' with h
  · intro w T hholder except hsilent _ o hw _ _
    cases hholder with
    | env hdefsv _ =>
      have hop := hdefs _ hdefsv
      obtain ⟨-, inst, henv⟩ := hroot _ hop
      rw [henv] at hw
      cases hw
    | cell hR _ _ hload =>
      obtain ⟨r', -, -, hEq⟩ := hR
      have hunk := hinitial.2.1 _ Token.unknown
        ⟨by rw [hEq]; rfl, rfl⟩
      rcases hsilent Token.unknown hunk with hEq' | hsil
      · cases hEq'
      · cases hsil
    | frame hf _ _ => rw [hframes] at hf; cases hf
    | defer hd _ _ => rw [hdefers] at hd; cases hd
    | snap hdefsm hm _ _ _ =>
      have hop := hdefs _ hdefsm
      rw [hop] at hm
      cases hm
  · intro r x hchain _ hdefsr o henv
    have hop := hdefs r hdefsr
    unfold chainOrigin at hchain
    cases hlen : p.ops.length with
    | zero => simp [hlen] at hchain
    | succ f =>
      rw [hlen] at hchain
      simp only [hop] at hchain
      cases hchain
  · intro o
    cases o with
    | site x =>
      exact ⟨.none, hinitial.2.2.1 _ _ (Or.inr ⟨rfl, rfl⟩)⟩
    | unknown r ty =>
      exact ⟨.unknown, hinitial.2.2.1 _ _ (Or.inl ⟨rfl, rfl⟩)⟩
  · intro _
    obtain ⟨blk, hb, -⟩ := Prog.wf_entry hwf
    have hclo := Prog.wf_entry_main hwf hb
    rw [hblk]
    unfold Prog.cloOf
    rw [hb]
    simp [hclo]
  · intro w T aobj hholder o hw _ hval
    cases hholder with
    | env hdefsv _ =>
      have hop := hdefs _ hdefsv
      obtain ⟨-, inst, henv⟩ := hroot _ hop
      rw [henv] at hw
      cases hw
    | cell _ _ _ _ =>
      rw [hw] at hval
      unfold ValToken at hval
      obtain ⟨r, -, -, rfl⟩ := hval
      exact hprovUnknown r
    | frame hf _ _ => rw [hframes] at hf; cases hf
    | defer hd _ _ => rw [hdefers] at hd; cases hd
    | snap hdefsm hm _ _ _ =>
      have hop := hdefs _ hdefsm
      rw [hop] at hm
      cases hm
  · intro w T hholder a₁ hkind o ht
    cases hholder with
    | env hdefsv _ =>
      have hop := hdefs _ hdefsv
      have haddr := vals_root_abstractStates hwf hop ht
      cases haddr
    | cell hR _ _ _ =>
      obtain ⟨r', -, -, hEq⟩ := hR
      have hunk := hinitial.2.1 _ Token.unknown
        ⟨by rw [hEq]; rfl, rfl⟩
      rcases hkind with hsilent | ⟨aobj, hsilent⟩ | haddr
      · cases hsilent Token.unknown hunk
      · rcases hsilent Token.unknown hunk with hEq' | hsil
        · cases hEq'
        · cases hsil
      · obtain ⟨c, hc⟩ := haddr Token.unknown hunk
        cases hc
    | frame hf _ _ => rw [hframes] at hf; cases hf
    | defer hd _ _ => rw [hdefers] at hd; cases hd
    | snap hdefsm hm _ _ _ =>
      have hop := hdefs _ hdefsm
      rw [hop] at hm
      cases hm
  · intro w T hholder a₁ hkind
    cases hholder with
    | env hdefsv _ =>
      have hop := hdefs _ hdefsv
      refine ⟨fun v _ hv _ o ht => ?_, fun c inst path _ hR _ _ o _ => ?_⟩
      · have hopv : p.ops[v]? = some (.root false) := hdefs v hv
        rw [hpt] at ht
        have haddr := vals_root_abstractStates hwf hopv ht
        cases haddr
      · rw [hpt]
        cases o with
        | site x =>
          exact ⟨.none, hinitial.2.2.1 _ _ (Or.inr ⟨rfl, rfl⟩)⟩
        | unknown r ty =>
          exact ⟨.unknown, hinitial.2.2.1 _ _ (Or.inl ⟨rfl, rfl⟩)⟩
    | cell hR _ _ _ =>
      obtain ⟨r', -, -, hEq⟩ := hR
      have hunk := hinitial.2.1 _ Token.unknown
        ⟨by rw [hEq]; rfl, rfl⟩
      rcases hkind with hsilent | ⟨aobj, hsilent⟩ | haddr
      · cases hsilent Token.unknown hunk
      · rcases hsilent Token.unknown hunk with hEq' | hsil
        · cases hEq'
        · cases hsil
      · obtain ⟨c, hc⟩ := haddr Token.unknown hunk
        cases hc
    | frame hf _ _ => rw [hframes] at hf; cases hf
    | defer hd _ _ => rw [hdefers] at hd; cases hd
    | snap hdefsm hm _ _ _ =>
      have hop := hdefs _ hdefsm
      rw [hop] at hm
      cases hm
  · intro w T hholder except hsilent o bobj hw _ _
    cases hholder with
    | env hdefsv _ =>
      have hop := hdefs _ hdefsv
      obtain ⟨-, inst, henv⟩ := hroot _ hop
      rw [henv] at hw
      cases hw
    | cell hR _ _ hload =>
      obtain ⟨r', -, -, hEq⟩ := hR
      have hunk := hinitial.2.1 _ Token.unknown
        ⟨by rw [hEq]; rfl, rfl⟩
      rcases hsilent Token.unknown hunk with hEq' | hsil
      · cases hEq'
      · cases hsil
    | frame hf _ _ => rw [hframes] at hf; cases hf
    | defer hd _ _ => rw [hdefers] at hd; cases hd
    | snap hdefsm hm _ _ _ =>
      have hop := hdefs _ hdefsm
      rw [hop] at hm
      cases hm
  · intro hjoin
    rw [hdefers] at hjoin
    exact absurd rfl hjoin.2.2.2.1
  · intro hjoin
    rw [hdefers] at hjoin
    exact absurd rfl hjoin.2.2.2.1
  · intro hjoin
    rw [hdefers] at hjoin
    exact absurd rfl hjoin.2.2.2.1
  · intro inst path o path' hR _
    obtain ⟨r, -, -, rfl⟩ := hR
    refine ⟨fun w _ => ⟨.unknown, by cases w <;> trivial,
      hcellUnknown r path'⟩, fun _ => Or.inr (hcellUnknown r path')⟩
  · intro w T hholder except hsilent o bobj hw _ _
    cases hholder with
    | env hdefsv _ =>
      have hop := hdefs _ hdefsv
      obtain ⟨-, inst, henv⟩ := hroot _ hop
      rw [henv] at hw
      cases hw
    | cell hR _ _ =>
      obtain ⟨r', -, -, hEq⟩ := hR
      have hunk := hinitial.2.1 _ Token.unknown
        ⟨by rw [hEq]; rfl, rfl⟩
      rcases hsilent Token.unknown hunk with hEq' | hsil
      · cases hEq'
      · cases hsil
    | frame hf _ _ => rw [hframes] at hf; cases hf
    | defer hd _ _ => rw [hdefers] at hd; cases hd
    | snap hdefsm hm _ _ _ =>
      have hop := hdefs _ hdefsm
      rw [hop] at hm
      cases hm
  · intro w T hholder except hsilent _ o hw _ _
    cases hholder with
    | env hdefsv _ =>
      have hop := hdefs _ hdefsv
      obtain ⟨-, inst, henv⟩ := hroot _ hop
      rw [henv] at hw
      cases hw
    | cell hR _ _ =>
      obtain ⟨r', -, -, hEq⟩ := hR
      have hunk := hinitial.2.1 _ Token.unknown
        ⟨by rw [hEq]; rfl, rfl⟩
      rcases hsilent Token.unknown hunk with hEq' | hsil
      · cases hEq'
      · cases hsil
    | frame hf _ _ => rw [hframes] at hf; cases hf
    | defer hd _ _ => rw [hdefers] at hd; cases hd
    | snap hdefsm hm _ _ _ =>
      have hop := hdefs _ hdefsm
      rw [hop] at hm
      cases hm
  · intro w T hholder hkind t ht
    cases hholder with
    | env hdefsv _ =>
      have hop := hdefs _ hdefsv
      obtain ⟨-, inst, henv⟩ := hroot _ hop
      refine Or.inl (ReachTok.val ?_ ht)
      apply hclosed.2.2.2.2
      show derivedDefs p (abstractStates p (0, 0)) _
      unfold derivedDefs
      simp only [hop]
    | cell hR _ _ hload =>
      obtain ⟨r', -, -, hEq⟩ := hR
      have hunk := hinitial.2.1 _ Token.unknown
        ⟨by rw [hEq]; rfl, rfl⟩
      rcases hkind with hsilent | ⟨aobj, hsilent⟩ | haddr
      · cases hsilent Token.unknown hunk
      · rcases hsilent Token.unknown hunk with hEq' | hsil
        · cases hEq'
        · cases hsil
      · obtain ⟨c, hc⟩ := haddr Token.unknown hunk
        cases hc
    | frame hf _ _ => rw [hframes] at hf; cases hf
    | defer hd _ _ => rw [hdefers] at hd; cases hd
    | snap hdefsm hm _ _ _ =>
      have hop := hdefs _ hdefsm
      rw [hop] at hm
      cases hm
  · intro r known hr hsrc
    obtain ⟨inst, hsrc | hsrc | hsrc | hsrc⟩ := hsrc
    · have hop := hdefs r hsrc.1
      rw [hop] at hr
      cases hr
      apply hclosed.2.2.2.2
      show derivedDefs p (abstractStates p (0, 0)) r
      unfold derivedDefs
      simp only [hop]
    · obtain ⟨f, hf, -, -⟩ := hsrc
      rw [hframes] at hf
      cases hf
    · obtain ⟨d, hd, -, -⟩ := hsrc
      rw [hdefers] at hd
      cases hd
    · obtain ⟨m, e, env, defs, hdefsm, hm, -, -, -⟩ := hsrc
      have hop := hdefs m hdefsm
      rw [hop] at hm
      cases hm

/-! ## Transport lemmas for preservation -/

theorem ReachTok.mono {p : Prog} {a a' : AState} (hle : a.le a') {t : Token}
    (h : ReachTok p a t) : ReachTok p a' t := by
  induction h with
  | val hdefs hvals =>
    exact .val (hle.2.2.2.2 _ hdefs) (hle.1 _ _ hvals)
  | cell _ halias hcells ih =>
    exact .cell ih halias (hle.2.1 _ _ hcells)

theorem SilentExcept.of_le {a a' : AState} {T T' : AVal} {aobj : AObj}
    (hle : ∀ o q, a.prov o q → a'.prov o q) (hsub : ∀ t, T t → T' t)
    (hprov : ∀ o, T (.obj o) → ∃ q, a.prov o q)
    (h : SilentExcept a' T' aobj) : SilentExcept a T aobj := by
  intro t ht
  rcases h t (hsub t ht) with rfl | hsil
  · exact Or.inl rfl
  · refine Or.inr ?_
    cases t with
    | obj o =>
      exact tokenSilent_of_le (fun q hq => hle o q hq)
        (hprov o ht) hsil
    | nil => exact hsil
    | unknown => cases hsil
    | addr c => cases hsil

theorem SilentCapable.of_le {a a' : AState} {T T' : AVal}
    (hle : ∀ o q, a.prov o q → a'.prov o q) (hsub : ∀ t, T t → T' t)
    (hprov : ∀ o, T (.obj o) → ∃ q, a.prov o q)
    (h : SilentCapable a' T') : SilentCapable a T := by
  intro t ht
  have hsil := h t (hsub t ht)
  cases t with
  | obj o =>
    exact tokenSilent_of_le (fun q hq => hle o q hq)
      (hprov o ht) hsil
  | nil => exact hsil
  | unknown => cases hsil
  | addr c => cases hsil

theorem ValToken.obj_inv {p : Prog} {R : Nat → AObj → Prop}
    {iv : Nat → Nat} {o : Nat} {aobj : AObj}
    (h : ValToken p R iv (.obj o) (.obj aobj)) : R o aobj := h

theorem ValToken.addr_inv {p : Prog} {R : Nat → AObj → Prop}
    {iv : Nat → Nat} {inst : Nat} {path : List CSel} {c : ACell}
    (h : ValToken p R iv (.addr inst path) (.addr c)) :
    R inst c.obj ∧ PathCorr iv path c.path := h

theorem ValToken.closure_inv {p : Prog} {R : Nat → AObj → Prop}
    {iv : Nat → Nat} {e x : Nat} {env : Nat → CVal}
    {defs : Nat → Prop}
    (h : ValToken p R iv (.closure e env defs) (.obj (.site x))) :
    p.ops[x]? = some (.mkClosure e) := h

theorem ValToken.unknown_token {p : Prog} {R : Nat → AObj → Prop}
    {iv : Nat → Nat} (w : CVal) : ValToken p R iv w .unknown := by
  cases w <;> trivial

/-- A heap update at one identity keeps another identity's
logged-fine state, and keeps its own where the new state is
disabled or carries a source, or the old one was disabled. -/
theorem LoggedFineObj.update {s : CState} {o o' : Nat} {pr' : CProv}
    (h : LoggedFineObj s o)
    (hnew : o' = o → pr'.disabled = true ∨
      Sources.meets Sources.all pr'.src = true ∨
      (∃ pr, s.heap o = some pr ∧ pr.disabled = true ∧
        pr'.disabled = pr.disabled)) :
    LoggedFineObj
      ({ s with heap := fun o'' => if o'' = o' then some pr'
        else s.heap o'' }) o := by
  obtain ⟨pr, hheap, hfine⟩ := h
  by_cases ho : o = o'
  · subst ho
    refine ⟨pr', by simp, ?_⟩
    rcases hnew rfl with hdis | hsrc | ⟨pr₀, hheap₀, hdis, hdis'⟩
    · exact Or.inl hdis
    · exact Or.inr hsrc
    · exact Or.inl (by rw [hdis', hdis])
  · refine ⟨pr, by simp only [ho, if_false]; exact hheap, hfine⟩

theorem Sources.meets_union_left {a b : Sources}
    (h : Sources.meets Sources.all a = true) :
    Sources.meets Sources.all (Sources.union a b) = true := by
  rcases a with ⟨a₁, a₂, a₃⟩
  rcases b with ⟨b₁, b₂, b₃⟩
  cases a₁ <;> cases a₂ <;> cases a₃ <;>
    cases b₁ <;> cases b₂ <;> cases b₃ <;>
    simp_all [Sources.meets, Sources.inter, Sources.union,
      Sources.all, Sources.empty]

theorem Sources.meets_inter_stored {a : Sources}
    (h : Sources.meets Sources.all (Sources.inter a Entry.Policy.stored)
      = true) :
    Sources.meets Sources.all a = true := by
  rcases a with ⟨a₁, a₂, a₃⟩
  cases a₁ <;> cases a₂ <;> cases a₃ <;>
    simp_all [Sources.meets, Sources.inter, Sources.all,
      Sources.empty, Entry.Policy.stored]

/-- The provenance sets a derived object may have are nonempty
where the receiver's is, for the effects that make an object from
a receiver. -/
theorem derivedProvs_nonempty {e : Entry} {ctx : CtxVal} {ps : ProvSet}
    (hmakes : makesObject e = true)
    (hctx : ctx .other ∨ ctx .fresh)
    (hne : (∃ q, ps q) ∨ e.effect = .emptySlot ∨
      e.effect = .fromGlobal ∨ e.effect = .returnsStored) :
    ∃ q, derivedProvs e ctx ps q ∨
      (e.effect = .returnsStored ∧ ¬ ctx .other ∧ ¬ ctx .fresh) := by
  unfold derivedProvs
  cases heff : e.effect with
  | copiesSlot =>
    rcases hne with hne | h | h | h
    · exact ⟨hne.choose, Or.inl hne.choose_spec⟩
    · rw [heff] at h; cases h
    · rw [heff] at h; cases h
    · rw [heff] at h; cases h
  | dropsSlot =>
    rcases hne with ⟨q, hq⟩ | h | h | h
    · unfold dropProvs
      cases q with
      | stored => exact ⟨.stored, Or.inl (Or.inl ⟨rfl, Or.inl hq⟩)⟩
      | unknown => exact ⟨.stored, Or.inl (Or.inl ⟨rfl, Or.inr hq⟩)⟩
      | none =>
        exact ⟨.none, Or.inl (Or.inr (Or.inl ⟨rfl, Or.inl hq⟩))⟩
      | event =>
        exact ⟨.none, Or.inl (Or.inr (Or.inl
          ⟨rfl, Or.inr (Or.inl hq)⟩))⟩
      | context =>
        exact ⟨.none, Or.inl (Or.inr (Or.inl
          ⟨rfl, Or.inr (Or.inr (Or.inl hq))⟩))⟩
      | fresh =>
        exact ⟨.none, Or.inl (Or.inr (Or.inl
          ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl hq)))⟩))⟩
      | disabled =>
        exact ⟨.disabled, Or.inl (Or.inr (Or.inr ⟨rfl, hq⟩))⟩
    · rw [heff] at h; cases h
    · rw [heff] at h; cases h
    · rw [heff] at h; cases h
  | setsSlot b =>
    cases b with
    | true =>
      unfold makesObject at hmakes
      rw [heff] at hmakes
      cases hmakes
    | false =>
      rcases hne with ⟨q, hq⟩ | h | h | h
      · unfold setCtxProvs
        by_cases hother : ctx .other
        · exact ⟨provOfSource e.recv,
            Or.inl ⟨⟨q, hq⟩, Or.inl ⟨rfl, hother⟩⟩⟩
        · by_cases hfresh : ctx .fresh
          · exact ⟨.fresh,
              Or.inl ⟨⟨q, hq⟩, Or.inr (Or.inl ⟨rfl, hfresh⟩)⟩⟩
          · rcases hctx with h | h
            · exact absurd h hother
            · exact absurd h hfresh
      · rw [heff] at h; cases h
      · rw [heff] at h; cases h
      · rw [heff] at h; cases h
  | emptySlot => exact ⟨.none, Or.inl rfl⟩
  | fromGlobal => exact ⟨.unknown, Or.inl rfl⟩
  | returnsStored =>
    by_cases hother : ctx .other
    · exact ⟨.stored, Or.inl (Or.inl ⟨rfl, hother⟩)⟩
    · by_cases hfresh : ctx .fresh
      · exact ⟨.fresh, Or.inl (Or.inr ⟨rfl, hfresh⟩)⟩
      · exact ⟨.stored, Or.inr ⟨rfl, hother, hfresh⟩⟩
  | _ =>
    unfold makesObject at hmakes
    rw [heff] at hmakes
    cases hmakes


theorem exitsJoin_cells_mem {p : Prog} {X : Point → AState}
    {bs : List Nat} {c : ACell} {t : Token}
    (h : (exitsJoin p X bs).cells c t) :
    ∃ b ∈ bs, (X (exitPoint p b)).cells c t := by
  unfold exitsJoin at h
  obtain ⟨s, hs, h'⟩ := joinList_cells_mem h
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hs
  exact ⟨b, hb, h'⟩

theorem closureEntryState_cells_mem {p : Prog} {X : Point → AState}
    {e : Nat} {c : ACell} {t : Token}
    (h : (closureEntryState p X e).cells c t) :
    ∃ pt, (X pt).cells c t := by
  unfold closureEntryState at h
  simp only [AState.join] at h
  rcases h with (h | h) | h
  · obtain ⟨s, hs, h'⟩ := joinList_cells_mem h
    obtain ⟨pt, -, rfl⟩ := List.mem_map.mp hs
    exact ⟨pt, h'⟩
  · by_cases hne : (pointsOf p fun op => op == .deferFn e).isEmpty
    · simp only [hne, if_true, AState.bot] at h
    · simp only [hne, Bool.false_eq_true, if_false, AState.join] at h
      rcases h with h | h
      · obtain ⟨b, -, hb⟩ := exitsJoin_cells_mem h
        exact ⟨exitPoint p b, hb⟩
      · obtain ⟨b, -, hb⟩ := exitsJoin_cells_mem h
        exact ⟨exitPoint p b, hb⟩
  · by_cases hesc : p.escaping e
    · simp only [hesc, if_true] at h
      obtain ⟨s, hs, h'⟩ := joinList_cells_mem h
      obtain ⟨pt, -, rfl⟩ := List.mem_map.mp hs
      exact ⟨pt, h'⟩
    · simp only [hesc, Bool.false_eq_true, if_false, AState.bot] at h

theorem escapingWrites_cells_mem {p : Prog} {X : Point → AState}
    {c : ACell} {t : Token} (h : (escapingWrites p X).cells c t) :
    ∃ pt, (X pt).cells c t := by
  unfold escapingWrites at h
  obtain ⟨b, -, hb⟩ := exitsJoin_cells_mem h
  exact ⟨exitPoint p b, hb⟩

theorem flow_cells_cases {p : Prog} {X : Point → AState} {pt : Point}
    {c : ACell} {t : Token} (h : (flow p X pt).cells c t) :
    (∃ b i x, pt = (b, i + 1) ∧ (instrsOf p b)[i]? = some x ∧
      (transfer p (X (b, i)) x).cells c t) ∨
    (∃ b, pt = (b, 0) ∧
      ((∃ q, (enterBlock p q b (X (exitPoint p q))).cells c t) ∨
        (closureEntryState p X b).cells c t)) ∨
    (pt = (0, 0) ∧ initialState.cells c t) ∨
    ∃ pt', (X pt').cells c t := by
  obtain ⟨b, i⟩ := pt
  unfold flow at h
  simp only [AState.join, derivedState, AState.bot] at h
  rcases h with (((h | h) | h) | h) | h
  · cases h
  · by_cases hpt : (b, i) = (0, 0)
    · simp only [hpt, if_true] at h
      exact Or.inr (Or.inr (Or.inl ⟨hpt, h⟩))
    · simp only [hpt, if_false] at h
  · cases i with
    | zero => cases h
    | succ i =>
      cases hx : (instrsOf p b)[i]? with
      | none =>
        simp only [hx, AState.bot] at h
      | some x =>
        simp only [hx] at h
        cases hop : p.ops[x]? with
        | some op =>
          cases op with
          | callFn e =>
            simp only [hop, AState.join] at h
            rcases h with h | h
            · exact Or.inl ⟨b, i, x, rfl, hx, h⟩
            · obtain ⟨b', -, hb'⟩ := exitsJoin_cells_mem h
              exact Or.inr (Or.inr (Or.inr ⟨exitPoint p b', hb'⟩))
          | _ =>
            simp only [hop] at h
            exact Or.inl ⟨b, i, x, rfl, hx, h⟩
        | none =>
          simp only [hop] at h
          exact Or.inl ⟨b, i, x, rfl, hx, h⟩
  · cases i with
    | zero =>
      by_cases hclo : (closureEntries p).contains b
      · simp only [hclo, if_true, AState.join] at h
        rcases h with h | h
        · obtain ⟨s, hs, h'⟩ := joinList_cells_mem h
          obtain ⟨q, -, rfl⟩ := List.mem_map.mp hs
          exact Or.inr (Or.inl ⟨b, rfl, Or.inl ⟨q, h'⟩⟩)
        · exact Or.inr (Or.inl ⟨b, rfl, Or.inr h⟩)
      · simp only [hclo, Bool.false_eq_true, if_false] at h
        obtain ⟨s, hs, h'⟩ := joinList_cells_mem h
        obtain ⟨q, -, rfl⟩ := List.mem_map.mp hs
        exact Or.inr (Or.inl ⟨b, rfl, Or.inl ⟨q, h'⟩⟩)
    | succ i => cases h
  · exact Or.inr (Or.inr (Or.inr (escapingWrites_cells_mem h)))

theorem enterBlock_vals_cases {p : Prog} {q b y : Nat} {s : AState}
    {t : Token} (h : (enterBlock p q b s).vals y t) :
    ∃ v, s.vals v t := by
  unfold enterBlock at h
  cases hb : p.blocks[b]? with
  | none =>
    simp only [hb, AState.bot] at h
  | some blk =>
    rw [hb] at h
    by_cases hy : y ∈ blk.phis
    · simp only [hy, if_true] at h
      cases hop : p.ops[y]? with
      | none =>
        simp only [hop] at h
      | some op =>
        cases op with
        | phi edges =>
          simp only [hop] at h
          cases hedge : edges[blk.preds.idxOf q]? with
          | none =>
            simp only [hedge] at h
          | some c =>
            simp only [hedge] at h
            exact ⟨c, h⟩
        | _ =>
          simp only [hop] at h
    · simp only [hy, if_false] at h
      exact ⟨y, h⟩

theorem enterBlock_cells {p : Prog} {q b : Nat} {s : AState} :
    (enterBlock p q b s).cells = s.cells ∨
    (enterBlock p q b s).cells = AState.bot.cells := by
  unfold enterBlock
  cases p.blocks[b]? with
  | none => exact Or.inr rfl
  | some blk => exact Or.inl rfl

theorem enterBlock_prov {p : Prog} {q b : Nat} {s : AState} :
    (enterBlock p q b s).prov = s.prov ∨
    (enterBlock p q b s).prov = AState.bot.prov := by
  unfold enterBlock
  cases p.blocks[b]? with
  | none => exact Or.inr rfl
  | some blk => exact Or.inl rfl

/-- Where an object token a transfer gives an id comes from: a
value or a cell of the state before, or the object the instruction
itself makes. -/
theorem transfer_vals_obj_origin {p : Prog} {s : AState} {x y : Nat}
    {o : AObj} (h : (transfer p s x).vals y (.obj o)) :
    (∃ v, s.vals v (.obj o)) ∨ (∃ c, s.cells c (.obj o)) ∨
    (o = .site x ∧ ∃ e, p.ops[x]? = some (.mkClosure e)) ∨
    (o = .site x ∧ ∃ ei recv fresh e,
      p.ops[x]? = some (.call ei recv fresh) ∧ catalog[ei]? = some e ∧
      makesObject e = true) := by
  unfold transfer at h
  cases hop : p.ops[x]? with
  | none =>
    simp only [hop] at h
    exact Or.inl ⟨y, h⟩
  | some op =>
    cases op with
    | unknown =>
      simp only [hop, AState.setCtx, AState.setVal] at h
      by_cases hy : y = x
      · subst hy
        simp only [if_true] at h
        cases h
      · simp only [hy, if_false] at h
        exact Or.inl ⟨y, h⟩
    | nilConst =>
      simp only [hop, AState.setVal] at h
      by_cases hy : y = x
      · subst hy
        simp only [if_true] at h
        cases h
      · simp only [hy, if_false] at h
        exact Or.inl ⟨y, h⟩
    | call ei recv fresh =>
      cases hcat : catalog[ei]? with
      | none =>
        simp only [hop, hcat, AState.setVal] at h
        by_cases hy : y = x
        · subst hy
          simp only [if_true] at h
          cases h
        · simp only [hy, if_false] at h
          exact Or.inl ⟨y, h⟩
      | some e =>
        simp only [hop, hcat] at h
        unfold callTransfer at h
        cases recv with
        | none =>
          cases he : e.recv with
          | none =>
            by_cases hmk : makesObject e = true
            · simp only [he, hmk, if_true, AState.setVal] at h
              by_cases hy : y = x
              · subst hy
                simp only [if_true] at h
                obtain rfl : o = .site y := by injection h
                exact Or.inr (Or.inr (Or.inr
                  ⟨rfl, ei, none, fresh, e, rfl, hcat, hmk⟩))
              · simp only [hy, if_false] at h
                exact Or.inl ⟨y, h⟩
            · by_cases hres : e.result = .none
              · simp only [he, hmk, Bool.false_eq_true, if_false, hres,
                  if_true, AState.setVal] at h
                by_cases hy : y = x
                · subst hy
                  simp only [if_true] at h
                · simp only [hy, if_false] at h
                  exact Or.inl ⟨y, h⟩
              · simp only [he, hmk, Bool.false_eq_true, if_false, hres,
                  if_false, AState.setVal] at h
                by_cases hy : y = x
                · subst hy
                  simp only [if_true] at h
                  cases h
                · simp only [hy, if_false] at h
                  exact Or.inl ⟨y, h⟩
          | _ =>
            simp only [he, AState.setVal] at h
            by_cases hy : y = x
            · subst hy
              simp only [if_true] at h
              cases h
            · simp only [hy, if_false] at h
              exact Or.inl ⟨y, h⟩
        | some r =>
          cases heff : e.effect with
          | setsSlot b =>
            cases b <;> simp only [heff, AState.setVal,
              AState.joinProv] at h
            · by_cases hy : y = x
              · subst hy
                simp only [if_true] at h
                rcases h with ⟨-, hEq⟩ | ⟨-, -, hEq⟩ | ⟨-, hEq⟩
                · obtain rfl : o = .site y := by injection hEq
                  exact Or.inr (Or.inr (Or.inr
                    ⟨rfl, ei, some r, fresh, e, rfl, hcat, by
                      unfold makesObject
                      rw [heff]⟩))
                · cases hEq
                · cases hEq
              · simp only [hy, if_false] at h
                exact Or.inl ⟨y, h⟩
            · by_cases hy : y = x
              · subst hy
                simp only [if_true] at h
                exact Or.inl ⟨r, h⟩
              · simp only [hy, if_false] at h
                exact Or.inl ⟨y, h⟩
          | unrelated =>
            simp only [heff, AState.setVal] at h
            by_cases hres : e.result = .none <;>
              simp only [hres, if_true, if_false] at h
            · by_cases hy : y = x
              · subst hy
                simp only [if_true] at h
              · simp only [hy, if_false] at h
                exact Or.inl ⟨y, h⟩
            · by_cases hy : y = x
              · subst hy
                simp only [if_true] at h
                obtain ⟨-, hEq⟩ := h
                cases hEq
              · simp only [hy, if_false] at h
                exact Or.inl ⟨y, h⟩
          | writes =>
            simp only [heff, AState.setVal] at h
            by_cases hy : y = x
            · subst hy
              simp only [if_true] at h
            · simp only [hy, if_false] at h
              exact Or.inl ⟨y, h⟩
          | logsDirectly =>
            simp only [heff, AState.setVal] at h
            by_cases hy : y = x
            · subst hy
              simp only [if_true] at h
            · simp only [hy, if_false] at h
              exact Or.inl ⟨y, h⟩
          | returnsSelf =>
            simp only [heff, AState.setVal] at h
            by_cases hy : y = x
            · subst hy
              simp only [if_true] at h
              exact Or.inl ⟨r, h⟩
            · simp only [hy, if_false] at h
              exact Or.inl ⟨y, h⟩
          | copiesSlot =>
            simp only [heff, AState.setVal, AState.joinProv] at h
            by_cases hy : y = x
            · subst hy
              simp only [if_true] at h
              rcases h with ⟨-, hEq⟩ | ⟨-, -, hEq⟩ | ⟨-, hEq⟩
              · obtain rfl : o = .site y := by injection hEq
                exact Or.inr (Or.inr (Or.inr
                  ⟨rfl, ei, some r, fresh, e, rfl, hcat, by
                    unfold makesObject
                    rw [heff]⟩))
              · cases hEq
              · cases hEq
            · simp only [hy, if_false] at h
              exact Or.inl ⟨y, h⟩
          | dropsSlot =>
            simp only [heff, AState.setVal, AState.joinProv] at h
            by_cases hy : y = x
            · subst hy
              simp only [if_true] at h
              rcases h with ⟨-, hEq⟩ | ⟨-, -, hEq⟩ | ⟨-, hEq⟩
              · obtain rfl : o = .site y := by injection hEq
                exact Or.inr (Or.inr (Or.inr
                  ⟨rfl, ei, some r, fresh, e, rfl, hcat, by
                    unfold makesObject
                    rw [heff]⟩))
              · cases hEq
              · cases hEq
            · simp only [hy, if_false] at h
              exact Or.inl ⟨y, h⟩
          | returnsStored =>
            simp only [heff, AState.setVal, AState.joinProv] at h
            by_cases hy : y = x
            · subst hy
              simp only [if_true] at h
              rcases h with ⟨-, hEq⟩ | ⟨-, -, hEq⟩ | ⟨-, hEq⟩
              · obtain rfl : o = .site y := by injection hEq
                exact Or.inr (Or.inr (Or.inr
                  ⟨rfl, ei, some r, fresh, e, rfl, hcat, by
                    unfold makesObject
                    rw [heff]⟩))
              · cases hEq
              · cases hEq
            · simp only [hy, if_false] at h
              exact Or.inl ⟨y, h⟩
          | emptySlot =>
            simp only [heff, AState.setVal, AState.joinProv] at h
            by_cases hy : y = x
            · subst hy
              simp only [if_true] at h
              rcases h with ⟨-, hEq⟩ | ⟨-, -, hEq⟩ | ⟨-, hEq⟩
              · obtain rfl : o = .site y := by injection hEq
                exact Or.inr (Or.inr (Or.inr
                  ⟨rfl, ei, some r, fresh, e, rfl, hcat, by
                    unfold makesObject
                    rw [heff]⟩))
              · cases hEq
              · cases hEq
            · simp only [hy, if_false] at h
              exact Or.inl ⟨y, h⟩
          | fromGlobal =>
            simp only [heff, AState.setVal, AState.joinProv] at h
            by_cases hy : y = x
            · subst hy
              simp only [if_true] at h
              rcases h with ⟨-, hEq⟩ | ⟨-, -, hEq⟩ | ⟨-, hEq⟩
              · obtain rfl : o = .site y := by injection hEq
                exact Or.inr (Or.inr (Or.inr
                  ⟨rfl, ei, some r, fresh, e, rfl, hcat, by
                    unfold makesObject
                    rw [heff]⟩))
              · cases hEq
              · cases hEq
            · simp only [hy, if_false] at h
              exact Or.inl ⟨y, h⟩
          | returnsNil =>
            simp only [heff, AState.setVal] at h
            by_cases hy : y = x
            · subst hy
              simp only [if_true] at h
              obtain ⟨-, hEq⟩ := h
              cases hEq
            · simp only [hy, if_false] at h
              exact Or.inl ⟨y, h⟩
          | updatesInPlace =>
            simp only [heff, AState.setVal] at h
            by_cases hy : y = x
            · subst hy
              simp only [if_true] at h
            · simp only [hy, if_false] at h
              exact Or.inl ⟨y, h⟩
    | litCall param arg =>
      simp only [hop] at h
      by_cases hy : y = param
      · subst hy
        simp only [if_true] at h
        exact Or.inl ⟨arg, h⟩
      · simp only [hy, if_false, AState.setVal] at h
        by_cases hyx : y = x
        · subst hyx
          simp only [if_true] at h
          exact Or.inl ⟨arg, h⟩
        · simp only [hyx, if_false] at h
          exact Or.inl ⟨y, h⟩
    | root known =>
      cases known with
      | true =>
        simp only [hop, AState.setVal] at h
        by_cases hy : y = x
        · subst hy
          simp only [if_true] at h
          cases h
        · simp only [hy, if_false] at h
          exact Or.inl ⟨y, h⟩
      | false =>
        simp only [hop] at h
        exact Or.inl ⟨y, h⟩
    | store a v =>
      simp only [hop] at h
      rw [storeTokens_vals] at h
      exact Or.inl ⟨y, h⟩
    | load a =>
      simp only [hop, AState.setCtx, AState.setVal] at h
      by_cases hy : y = x
      · subst hy
        simp only [if_true] at h
        rcases loadTokens_cases h with ⟨c, -, hc⟩ | ⟨-, hEq⟩
        · exact Or.inr (Or.inl ⟨c, hc⟩)
        · cases hEq
      · simp only [hy, if_false] at h
        exact Or.inl ⟨y, h⟩
    | mkClosure e =>
      simp only [hop, AState.setVal] at h
      by_cases hy : y = x
      · subst hy
        simp only [if_true] at h
        obtain rfl : o = .site y := by injection h
        exact Or.inr (Or.inr (Or.inl ⟨rfl, e, rfl⟩))
      · simp only [hy, if_false] at h
        exact Or.inl ⟨y, h⟩
    | _ =>
      simp only [hop] at h
      exact Or.inl ⟨y, h⟩

theorem transfer_cells_obj_origin {p : Prog} {s : AState} {x : Nat}
    {c : ACell} {o : AObj} (h : (transfer p s x).cells c (.obj o)) :
    (∃ c', s.cells c' (.obj o)) ∨ (∃ v, s.vals v (.obj o)) := by
  unfold transfer at h
  cases hop : p.ops[x]? with
  | none =>
    simp only [hop] at h
    exact Or.inl ⟨c, h⟩
  | some op =>
    cases op with
    | unknown =>
      simp only [hop, AState.setCtx, AState.setVal] at h
      rcases havoc_cells_cases h with h | ⟨-, hEq⟩
      · exact Or.inl ⟨c, h⟩
      · cases hEq
    | call ei recv fresh =>
      cases hcat : catalog[ei]? with
      | none =>
        simp only [hop, hcat, AState.setVal] at h
        rcases havoc_cells_cases h with h | ⟨-, hEq⟩
        · exact Or.inl ⟨c, h⟩
        · cases hEq
      | some e =>
        simp only [hop, hcat] at h
        unfold callTransfer at h
        cases recv with
        | none =>
          cases he : e.recv with
          | none =>
            by_cases hmk : makesObject e = true
            · simp only [he, hmk, if_true, AState.setVal,
                AState.joinProv] at h
              rcases h with h | ⟨-, hEq⟩
              · exact Or.inl ⟨c, h⟩
              · cases hEq
            · by_cases hres : e.result = .none <;>
                simp only [he, hmk, Bool.false_eq_true, if_false, hres,
                  if_true, AState.setVal] at h
              · exact Or.inl ⟨c, h⟩
              · exact Or.inl ⟨c, h⟩
          | _ =>
            simp only [he, AState.setVal] at h
            rcases havoc_cells_cases h with h | ⟨-, hEq⟩
            · exact Or.inl ⟨c, h⟩
            · cases hEq
        | some r =>
          cases heff : e.effect with
          | setsSlot b =>
            cases b <;> simp only [heff, AState.setVal,
              AState.joinProv] at h
            · rcases h with h | ⟨-, hEq⟩
              · exact Or.inl ⟨c, h⟩
              · cases hEq
            · exact Or.inl ⟨c, h⟩
          | unrelated =>
            simp only [heff, AState.setVal] at h
            by_cases hres : e.result = .none <;>
              simp only [hres, if_true, if_false] at h <;>
              exact Or.inl ⟨c, h⟩
          | _ =>
            simp only [heff, AState.setVal, AState.joinProv] at h
            first
              | exact Or.inl ⟨c, h⟩
              | (rcases h with h | ⟨-, hEq⟩
                 · exact Or.inl ⟨c, h⟩
                 · cases hEq)
    | store a v =>
      simp only [hop] at h
      rcases storeTokens_cells_cases h with h | h
      · exact Or.inl ⟨c, h⟩
      · exact Or.inr ⟨v, h⟩
    | root known =>
      cases known with
      | true =>
        simp only [hop, AState.setVal] at h
        rcases h with h | ⟨-, hEq⟩
        · exact Or.inl ⟨c, h⟩
        · cases hEq
      | false =>
        simp only [hop] at h
        exact Or.inl ⟨c, h⟩
    | _ =>
      simp only [hop, AState.setVal, AState.setCtx] at h
      exact Or.inl ⟨c, h⟩

set_option maxRecDepth 10000 in
theorem catalog_makesObject_recv_none {e : Entry} (he : e ∈ catalog)
    (hmk : makesObject e = true) (hrecv : e.recv = .none) :
    e.effect = .emptySlot ∨ e.effect = .fromGlobal ∨
    e.effect = .returnsStored := by
  revert e he hmk hrecv
  decide

/-- A transfer keeps a nonempty provenance nonempty: weak writes
join, strong writes replace with a source, `fresh`, `stored` or
`disabled`, and a derived object's provenance is nonempty where
its receiver's is. -/
theorem transfer_prov_nonempty {p : Prog} {s : AState} {x : Nat}
    {o : AObj} (hne : ∃ q, s.prov o q) :
    ∃ q, (transfer p s x).prov o q := by
  unfold transfer
  cases hop : p.ops[x]? with
  | none =>
    simp only [hop]
    exact hne
  | some op =>
    cases op with
    | unknown =>
      simp only [hop, AState.setCtx, AState.setVal]
      obtain ⟨q, hq⟩ := hne
      exact ⟨q, Or.inl hq⟩
    | call ei recv fresh =>
      cases hcat : catalog[ei]? with
      | none =>
        simp only [hop, hcat, AState.setVal]
        obtain ⟨q, hq⟩ := hne
        exact ⟨q, Or.inl hq⟩
      | some e =>
        simp only [hop, hcat]
        unfold callTransfer
        cases recv with
        | none =>
          cases he : e.recv with
          | none =>
            by_cases hmk : makesObject e = true
            · simp only [he, hmk, if_true, AState.setVal]
              by_cases ho : o = .site x
              · subst ho
                obtain ⟨q, hq | hq⟩ := derivedProvs_nonempty (ctx := ctxOfBool fresh) hmk
                  (by cases fresh <;> unfold ctxOfBool <;> simp)
                  (by
                    rcases catalog_makesObject_recv_none
                        (List.mem_of_getElem? hcat) hmk he with
                      h | h | h
                    · exact Or.inr (Or.inl h)
                    · exact Or.inr (Or.inr (Or.inl h))
                    · exact Or.inr (Or.inr (Or.inr h)))
                · exact ⟨q, Or.inr ⟨rfl, hq⟩⟩
                · obtain ⟨heff, hother, hfresh⟩ := hq
                  cases fresh <;> simp [ctxOfBool] at hother hfresh
              · obtain ⟨q, hq⟩ := hne
                exact ⟨q, Or.inl hq⟩
            · by_cases hres : e.result = .none <;>
                simp only [he, hmk, Bool.false_eq_true, if_false, hres,
                  if_true, AState.setVal]
              · exact hne
              · exact hne
          | _ =>
            simp only [he, AState.setVal]
            obtain ⟨q, hq⟩ := hne
            exact ⟨q, Or.inl hq⟩
        | some r =>
          cases heff : e.effect with
          | setsSlot b =>
            cases b with
            | true =>
              simp only [heff, AState.setVal]
              by_cases hstrong : strongProvObject p r o ∧
                  (∀ t, s.vals r t ↔ t = .obj o)
              · by_cases hother : (ctxOfBool fresh) .other
                · refine ⟨provOfSource e.recv, ?_⟩
                  rw [if_pos hstrong]
                  unfold setCtxProvs
                  exact ⟨hne, Or.inl ⟨rfl, hother⟩⟩
                · have hfresh : (ctxOfBool fresh) .fresh := by
                    cases fresh <;> simp_all [ctxOfBool]
                  refine ⟨.fresh, ?_⟩
                  rw [if_pos hstrong]
                  unfold setCtxProvs
                  exact ⟨hne, Or.inr (Or.inl ⟨rfl, hfresh⟩)⟩
              · obtain ⟨q, hq⟩ := hne
                refine ⟨q, ?_⟩
                rw [if_neg hstrong]
                exact Or.inl hq
            | false =>
              simp only [heff, AState.setVal]
              by_cases ho : o = .site x
              · subst ho
                by_cases hrecv : ∃ o', s.vals r (.obj o')
                · obtain ⟨o', ho'⟩ := hrecv
                  by_cases hprov : ∃ q, s.prov o' q
                  · obtain ⟨q, hq | hq⟩ := derivedProvs_nonempty (ctx := ctxOfBool fresh)
                        (by unfold makesObject; rw [heff])
                        (by cases fresh <;> unfold ctxOfBool <;> simp)
                        (Or.inl hprov)
                    · exact ⟨q, Or.inr ⟨rfl, Or.inl ⟨o', ho', hq⟩⟩⟩
                    · obtain ⟨heff', -, -⟩ := hq
                      rw [heff] at heff'
                      cases heff'
                  · obtain ⟨q, hq⟩ := hne
                    exact ⟨q, Or.inl hq⟩
                · obtain ⟨q, hq⟩ := hne
                  exact ⟨q, Or.inl hq⟩
              · obtain ⟨q, hq⟩ := hne
                exact ⟨q, Or.inl hq⟩
          | returnsNil =>
            simp only [heff, AState.setVal]
            by_cases hstrong : strongProvObject p r o ∧
                (∀ t, s.vals r t ↔ t = .obj o)
            · refine ⟨.disabled, ?_⟩
              rw [if_pos hstrong]
              exact ⟨rfl, ⟨.obj o, (hstrong.2 _).mpr rfl⟩⟩
            · obtain ⟨q, hq⟩ := hne
              refine ⟨q, ?_⟩
              rw [if_neg hstrong]
              exact Or.inl hq
          | unrelated =>
            simp only [heff, AState.setVal]
            by_cases hres : e.result = .none <;>
              simp only [hres, if_true, if_false]
            · exact hne
            · exact hne
          | _ =>
            simp only [heff, AState.setVal]
            first
              | exact hne
              | (obtain ⟨q, hq⟩ := hne
                 exact ⟨q, Or.inl hq⟩)
              | (by_cases ho : o = .site x
                 · subst ho
                   obtain ⟨q, hq⟩ := hne
                   exact ⟨q, Or.inl hq⟩
                 · obtain ⟨q, hq⟩ := hne
                   exact ⟨q, Or.inl hq⟩)
    | store a v =>
      simp only [hop]
      rw [storeTokens_prov]
      exact hne
    | root known =>
      cases known with
      | true =>
        simp only [hop, AState.setVal]
        exact hne
      | false =>
        simp only [hop]
        exact hne
    | _ =>
      simp only [hop, AState.setVal, AState.setCtx]
      exact hne


/-- The object tokens whose provenance may be empty at a point: a
closure's own site and a local variable's root object, whose
provenance no transfer writes, and a call's own site, whose
derived provenance is empty where its receiver token is a
closure or root site token, whose provenance is empty. None is
silent, so a silent holder never holds one. -/
def ProvExc (p : Prog) (o : AObj) : Prop :=
  ∃ x, o = .site x ∧
    ((∃ e, p.ops[x]? = some (.mkClosure e)) ∨
      p.ops[x]? = some (.root true) ∨
      ∃ ei recv fresh e, p.ops[x]? = some (.call ei recv fresh) ∧
        catalog[ei]? = some e ∧ makesObject e = true)

theorem exitsJoin_prov_nonempty {p : Prog} {bs : List Nat} {b : Nat}
    {o : AObj} (hb : b ∈ bs)
    (hne : ∃ q, (abstractStates p (exitPoint p b)).prov o q) :
    ∃ q, (exitsJoin p (abstractStates p) bs).prov o q := by
  obtain ⟨q, hq⟩ := hne
  exact ⟨q, AState.le_joinList_of_mem
    (List.mem_map.mpr ⟨b, hb, rfl⟩) |>.2.2.1 o q hq⟩

theorem closureEntryState_prov_of_vals_token {p : Prog}
    {X : Point → AState} {e y : Nat} {o : AObj}
    (h : (closureEntryState p X e).vals y (.obj o))
    (hX : ∀ pt v o', (X pt).vals v (.obj o') →
      (∃ q, (abstractStates p pt).prov o' q) ∨ ProvExc p o') :
    (∃ q, (closureEntryState p (abstractStates p) e).prov o q) ∨
      ProvExc p o := by
  unfold closureEntryState at h ⊢
  simp only [AState.join] at h ⊢
  rcases h with (h | h) | h
  · obtain ⟨s, hs, hst⟩ := joinList_vals_mem h
    obtain ⟨pt, hpt, rfl⟩ := List.mem_map.mp hs
    rcases hX pt y o hst with ⟨q, hq⟩ | hexc
    · refine Or.inl ⟨q, Or.inl (Or.inl ?_)⟩
      exact AState.le_joinList_of_mem
        (List.mem_map.mpr ⟨pt, hpt, rfl⟩) |>.2.2.1 o q hq
    · exact Or.inr hexc
  · by_cases hempty : (pointsOf p fun op => op == .deferFn e).isEmpty
    · simp only [hempty, if_true, AState.bot] at h
    · simp only [hempty, Bool.false_eq_true, if_false, AState.join] at h ⊢
      rcases h with h | h
      · obtain ⟨b, hb, hbt⟩ := exitsJoin_vals_mem h
        rcases hX (exitPoint p b) y o hbt with hne | hexc
        · exact Or.inl ⟨(exitsJoin_prov_nonempty hb hne).choose,
            Or.inl (Or.inr (Or.inl
              (exitsJoin_prov_nonempty hb hne).choose_spec))⟩
        · exact Or.inr hexc
      · obtain ⟨b, hb, hbt⟩ := exitsJoin_vals_mem h
        rcases hX (exitPoint p b) y o hbt with hne | hexc
        · exact Or.inl ⟨(exitsJoin_prov_nonempty hb hne).choose,
            Or.inl (Or.inr (Or.inr
              (exitsJoin_prov_nonempty hb hne).choose_spec))⟩
        · exact Or.inr hexc
  · by_cases hesc : p.escaping e
    · simp only [hesc, if_true] at h ⊢
      obtain ⟨s, hs, hst⟩ := joinList_vals_mem h
      obtain ⟨pt, hpt, rfl⟩ := List.mem_map.mp hs
      rcases hX pt y o hst with ⟨q, hq⟩ | hexc
      · refine Or.inl ⟨q, Or.inr ?_⟩
        exact AState.le_joinList_of_mem
          (List.mem_map.mpr ⟨pt, hpt, rfl⟩) |>.2.2.1 o q hq
      · exact Or.inr hexc
    · simp only [hesc, Bool.false_eq_true, if_false, AState.bot] at h

theorem closureEntryState_prov_of_cells_token {p : Prog}
    {X : Point → AState} {e : Nat} {c : ACell} {o : AObj}
    (h : (closureEntryState p X e).cells c (.obj o))
    (hX : ∀ pt c' o', (X pt).cells c' (.obj o') →
      (∃ q, (abstractStates p pt).prov o' q) ∨ ProvExc p o') :
    (∃ q, (closureEntryState p (abstractStates p) e).prov o q) ∨
      ProvExc p o := by
  unfold closureEntryState at h ⊢
  simp only [AState.join] at h ⊢
  rcases h with (h | h) | h
  · obtain ⟨s, hs, hst⟩ := joinList_cells_mem h
    obtain ⟨pt, hpt, rfl⟩ := List.mem_map.mp hs
    rcases hX pt c o hst with ⟨q, hq⟩ | hexc
    · refine Or.inl ⟨q, Or.inl (Or.inl ?_)⟩
      exact AState.le_joinList_of_mem
        (List.mem_map.mpr ⟨pt, hpt, rfl⟩) |>.2.2.1 o q hq
    · exact Or.inr hexc
  · by_cases hempty : (pointsOf p fun op => op == .deferFn e).isEmpty
    · simp only [hempty, if_true, AState.bot] at h
    · simp only [hempty, Bool.false_eq_true, if_false, AState.join] at h ⊢
      rcases h with h | h
      · obtain ⟨b, hb, hbt⟩ := exitsJoin_cells_mem h
        rcases hX (exitPoint p b) c o hbt with hne | hexc
        · exact Or.inl ⟨(exitsJoin_prov_nonempty hb hne).choose,
            Or.inl (Or.inr (Or.inl
              (exitsJoin_prov_nonempty hb hne).choose_spec))⟩
        · exact Or.inr hexc
      · obtain ⟨b, hb, hbt⟩ := exitsJoin_cells_mem h
        rcases hX (exitPoint p b) c o hbt with hne | hexc
        · exact Or.inl ⟨(exitsJoin_prov_nonempty hb hne).choose,
            Or.inl (Or.inr (Or.inr
              (exitsJoin_prov_nonempty hb hne).choose_spec))⟩
        · exact Or.inr hexc
  · by_cases hesc : p.escaping e
    · simp only [hesc, if_true] at h ⊢
      obtain ⟨s, hs, hst⟩ := joinList_cells_mem h
      obtain ⟨pt, hpt, rfl⟩ := List.mem_map.mp hs
      rcases hX pt c o hst with ⟨q, hq⟩ | hexc
      · refine Or.inl ⟨q, Or.inr ?_⟩
        exact AState.le_joinList_of_mem
          (List.mem_map.mpr ⟨pt, hpt, rfl⟩) |>.2.2.1 o q hq
      · exact Or.inr hexc
    · simp only [hesc, Bool.false_eq_true, if_false, AState.bot] at h

theorem escapingWrites_prov_of_vals_token {p : Prog}
    {X : Point → AState} {y : Nat} {o : AObj}
    (h : (escapingWrites p X).vals y (.obj o))
    (hX : ∀ pt v o', (X pt).vals v (.obj o') →
      (∃ q, (abstractStates p pt).prov o' q) ∨ ProvExc p o') :
    (∃ q, (escapingWrites p (abstractStates p)).prov o q) ∨
      ProvExc p o := by
  unfold escapingWrites at h ⊢
  obtain ⟨b, hb, hbt⟩ := exitsJoin_vals_mem h
  rcases hX (exitPoint p b) y o hbt with hne | hexc
  · exact Or.inl (exitsJoin_prov_nonempty hb hne)
  · exact Or.inr hexc

theorem escapingWrites_prov_of_cells_token {p : Prog}
    {X : Point → AState} {c : ACell} {o : AObj}
    (h : (escapingWrites p X).cells c (.obj o))
    (hX : ∀ pt c' o', (X pt).cells c' (.obj o') →
      (∃ q, (abstractStates p pt).prov o' q) ∨ ProvExc p o') :
    (∃ q, (escapingWrites p (abstractStates p)).prov o q) ∨
      ProvExc p o := by
  unfold escapingWrites at h ⊢
  obtain ⟨b, hb, hbt⟩ := exitsJoin_cells_mem h
  rcases hX (exitPoint p b) c o hbt with hne | hexc
  · exact Or.inl (exitsJoin_prov_nonempty hb hne)
  · exact Or.inr hexc

/-- The object a call makes has nonempty provenance after it,
where every object token before it does in the state the
provenance is read in: a derived object's provenance comes from
its receiver's, and the effects that make an object with no
receiver make one whose provenance is `none`, `unknown` or
`stored`/`fresh`. -/
theorem transfer_site_prov_nonempty {p : Prog} {s a : AState}
    {x y : Nat}
    (h : (transfer p s x).vals y (.obj (.site x)))
    (hop : ∃ ei recv fresh e, p.ops[x]? = some (.call ei recv fresh) ∧
      catalog[ei]? = some e ∧ makesObject e = true)
    (hs : ∀ v t, s.vals v t → a.vals v t)
    (hprov : ∀ v o, s.vals v (.obj o) → ∃ q, a.prov o q) :
    ∃ q, (transfer p a x).prov (.site x) q := by
  obtain ⟨ei, recv, fresh, e, hop, hcat, hmk⟩ := hop
  have hctx : ctxOfBool fresh .other ∨ ctxOfBool fresh .fresh := by
    cases fresh <;> simp [ctxOfBool]
  have hderived : ∀ ps : ProvSet,
      (∃ q, ps q) ∨ e.effect = .emptySlot ∨
        e.effect = .fromGlobal ∨ e.effect = .returnsStored →
      ∃ q, derivedProvs e (ctxOfBool fresh) ps q := by
    intro ps hne
    rcases derivedProvs_nonempty hmk hctx hne with ⟨q, hq | ⟨-, hno, hnf⟩⟩
    · exact ⟨q, hq⟩
    · rcases hctx with hctx | hctx
      · exact absurd hctx hno
      · exact absurd hctx hnf
  unfold transfer at h ⊢
  simp only [hop, hcat] at h ⊢
  unfold callTransfer at h ⊢
  cases recv with
  | none =>
    cases he : e.recv with
    | none =>
      simp only [he, hmk, if_true, AState.setVal, AState.joinProv] at h ⊢
      rcases catalog_makesObject_recv_none (List.mem_of_getElem? hcat)
          hmk he with heff | heff | heff
      · obtain ⟨q, hq⟩ := hderived ProvSet.empty
          (Or.inr (Or.inl heff))
        exact ⟨q, Or.inr ⟨trivial, hq⟩⟩
      · obtain ⟨q, hq⟩ := hderived ProvSet.empty
          (Or.inr (Or.inr (Or.inl heff)))
        exact ⟨q, Or.inr ⟨trivial, hq⟩⟩
      · obtain ⟨q, hq⟩ := hderived ProvSet.empty
          (Or.inr (Or.inr (Or.inr heff)))
        exact ⟨q, Or.inr ⟨trivial, hq⟩⟩
    | _ =>
      simp only [he, AState.setVal, havoc] at h
      by_cases hy : y = x
      · subst hy
        simp only [if_true] at h
        cases h
      · simp only [hy, if_false] at h
        simp only [he, AState.setVal, havoc] at ⊢
        obtain ⟨q, hq⟩ := hprov y (.site x) h
        exact ⟨q, Or.inl hq⟩
  | some r =>
    cases heff : e.effect with
    | setsSlot b =>
      cases b with
      | false =>
        simp only [heff, AState.setVal, AState.joinProv] at h ⊢
        by_cases hy : y = x
        · subst hy
          simp only [if_true] at h
          rcases h with ⟨⟨o', ho'⟩ | hunk | ⟨hnil, hres⟩, -⟩ |
            ⟨-, -, hEq⟩ | ⟨-, hEq⟩
          · obtain ⟨q, hq⟩ := hderived (a.prov o')
              (Or.inl (hprov r o' ho'))
            exact ⟨q, Or.inr ⟨trivial, Or.inl ⟨o', hs r _ ho', hq⟩⟩⟩
          · obtain ⟨q, hq⟩ := hderived (ProvSet.single .unknown)
              (Or.inl ⟨.unknown, rfl⟩)
            exact ⟨q, Or.inr ⟨trivial, Or.inr (Or.inl
              ⟨hs r _ hunk, hq⟩)⟩⟩
          · refine ⟨.unknown, Or.inr ⟨trivial, Or.inr (Or.inr ?_)⟩⟩
            rcases hnil with hnil | ⟨c, hc⟩
            · exact ⟨Or.inl (hs r _ hnil), hres, rfl⟩
            · exact ⟨Or.inr ⟨c, hs r _ hc⟩, hres, rfl⟩
          · cases hEq
          · cases hEq
        · simp only [hy, if_false] at h
          obtain ⟨q, hq⟩ := hprov y (.site x) h
          exact ⟨q, Or.inl hq⟩
      | true =>
        exact absurd hmk (by unfold makesObject; rw [heff]; simp)
    | copiesSlot =>
      simp only [heff, AState.setVal, AState.joinProv] at h ⊢
      by_cases hy : y = x
      · subst hy
        simp only [if_true] at h
        rcases h with ⟨⟨o', ho'⟩ | hunk | ⟨hnil, hres⟩, -⟩ |
          ⟨-, -, hEq⟩ | ⟨-, hEq⟩
        · obtain ⟨q, hq⟩ := hderived (a.prov o') (Or.inl (hprov r o' ho'))
          exact ⟨q, Or.inr ⟨trivial, Or.inl ⟨o', hs r _ ho', hq⟩⟩⟩
        · obtain ⟨q, hq⟩ := hderived (ProvSet.single .unknown)
            (Or.inl ⟨.unknown, rfl⟩)
          exact ⟨q, Or.inr ⟨trivial, Or.inr (Or.inl
            ⟨hs r _ hunk, hq⟩)⟩⟩
        · refine ⟨.unknown, Or.inr ⟨trivial, Or.inr (Or.inr ?_)⟩⟩
          rcases hnil with hnil | ⟨c, hc⟩
          · exact ⟨Or.inl (hs r _ hnil), hres, rfl⟩
          · exact ⟨Or.inr ⟨c, hs r _ hc⟩, hres, rfl⟩
        · cases hEq
        · cases hEq
      · simp only [hy, if_false] at h
        obtain ⟨q, hq⟩ := hprov y (.site x) h
        exact ⟨q, Or.inl hq⟩
    | dropsSlot =>
      simp only [heff, AState.setVal, AState.joinProv] at h ⊢
      by_cases hy : y = x
      · subst hy
        simp only [if_true] at h
        rcases h with ⟨⟨o', ho'⟩ | hunk | ⟨hnil, hres⟩, -⟩ |
          ⟨-, -, hEq⟩ | ⟨-, hEq⟩
        · obtain ⟨q, hq⟩ := hderived (a.prov o') (Or.inl (hprov r o' ho'))
          exact ⟨q, Or.inr ⟨trivial, Or.inl ⟨o', hs r _ ho', hq⟩⟩⟩
        · obtain ⟨q, hq⟩ := hderived (ProvSet.single .unknown)
            (Or.inl ⟨.unknown, rfl⟩)
          exact ⟨q, Or.inr ⟨trivial, Or.inr (Or.inl
            ⟨hs r _ hunk, hq⟩)⟩⟩
        · refine ⟨.unknown, Or.inr ⟨trivial, Or.inr (Or.inr ?_)⟩⟩
          rcases hnil with hnil | ⟨c, hc⟩
          · exact ⟨Or.inl (hs r _ hnil), hres, rfl⟩
          · exact ⟨Or.inr ⟨c, hs r _ hc⟩, hres, rfl⟩
        · cases hEq
        · cases hEq
      · simp only [hy, if_false] at h
        obtain ⟨q, hq⟩ := hprov y (.site x) h
        exact ⟨q, Or.inl hq⟩
    | emptySlot | fromGlobal | returnsStored =>
      simp only [heff, AState.setVal, AState.joinProv] at h ⊢
      by_cases hy : y = x
      · subst hy
        simp only [if_true] at h
        rcases h with ⟨⟨o', ho'⟩ | hunk | ⟨hnil, hres⟩, -⟩ |
          ⟨-, -, hEq⟩ | ⟨-, hEq⟩
        · obtain ⟨q, hq⟩ := hderived (a.prov o') (Or.inl (hprov r o' ho'))
          exact ⟨q, Or.inr ⟨trivial, Or.inl ⟨o', hs r _ ho', hq⟩⟩⟩
        · obtain ⟨q, hq⟩ := hderived (ProvSet.single .unknown)
            (Or.inl ⟨.unknown, rfl⟩)
          exact ⟨q, Or.inr ⟨trivial, Or.inr (Or.inl
            ⟨hs r _ hunk, hq⟩)⟩⟩
        · refine ⟨.unknown, Or.inr ⟨trivial, Or.inr (Or.inr ?_)⟩⟩
          rcases hnil with hnil | ⟨c, hc⟩
          · exact ⟨Or.inl (hs r _ hnil), hres, rfl⟩
          · exact ⟨Or.inr ⟨c, hs r _ hc⟩, hres, rfl⟩
        · cases hEq
        · cases hEq
      · simp only [hy, if_false] at h
        obtain ⟨q, hq⟩ := hprov y (.site x) h
        exact ⟨q, Or.inl hq⟩
    | _ =>
      simp only [heff] at h
      exact absurd hmk (by unfold makesObject; rw [heff]; simp)


theorem ReachTok_subset {p : Prog} {s a : AState} {t : Token}
    (hv : ∀ v u, s.vals v u → a.vals v u)
    (hc : ∀ c u, s.cells c u → a.cells c u)
    (hdefs : ∀ v, s.defs v → a.defs v)
    (h : ReachTok p s t) : ReachTok p a t := by
  induction h with
  | val hdef hval => exact ReachTok.val (hdefs _ hdef) (hv _ _ hval)
  | cell _ halias hcell ih => exact ReachTok.cell ih halias (hc _ _ hcell)

/-- A transfer's values from a state whose values and cells are
below another's are below that state's transfer values: a result
token's condition reads a receiver, argument or cell token of the
state before. -/
theorem transfer_vals_subset {p : Prog} {s a : AState} {x y : Nat}
    {t : Token}
    (hv : ∀ v u, s.vals v u → a.vals v u)
    (hc : ∀ c u, s.cells c u → a.cells c u)
    (h : (transfer p s x).vals y t) :
    (transfer p a x).vals y t := by
  unfold transfer at h ⊢
  cases hop : p.ops[x]? with
  | none =>
    simp only [hop] at h ⊢
    exact hv y t h
  | some op =>
    cases op with
    | unknown =>
      simp only [hop, AState.setCtx, AState.setVal, havoc] at h ⊢
      by_cases hy : y = x
      · subst hy
        simp only [if_true] at h ⊢
        exact h
      · simp only [hy, if_false] at h ⊢
        exact hv y t h
    | nilConst =>
      simp only [hop, AState.setVal] at h ⊢
      by_cases hy : y = x
      · subst hy
        simp only [if_true] at h ⊢
        exact h
      · simp only [hy, if_false] at h ⊢
        exact hv y t h
    | call ei recv fresh =>
      cases hcat : catalog[ei]? with
      | none =>
        simp only [hop, hcat, AState.setVal, havoc] at h ⊢
        by_cases hy : y = x
        · subst hy
          simp only [if_true] at h ⊢
          exact h
        · simp only [hy, if_false] at h ⊢
          exact hv y t h
      | some e =>
        simp only [hop, hcat] at h ⊢
        unfold callTransfer at h ⊢
        cases recv with
        | none =>
          cases he : e.recv with
          | none =>
            by_cases hmk : makesObject e = true
            · simp only [he, hmk, if_true, AState.setVal,
                AState.joinProv] at h ⊢
              by_cases hy : y = x
              · subst hy
                simp only [if_true] at h ⊢
                exact h
              · simp only [hy, if_false] at h ⊢
                exact hv y t h
            · by_cases hres : e.result = .none <;>
                simp only [he, hmk, Bool.false_eq_true, if_false, hres,
                  if_true, AState.setVal] at h ⊢
              · by_cases hy : y = x
                · subst hy
                  simp only [if_true] at h
                · simp only [hy, if_false] at h ⊢
                  exact hv y t h
              · by_cases hy : y = x
                · subst hy
                  simp only [if_true] at h ⊢
                  exact h
                · simp only [hy, if_false] at h ⊢
                  exact hv y t h
          | _ =>
            simp only [he, AState.setVal, havoc] at h ⊢
            by_cases hy : y = x
            · subst hy
              simp only [if_true] at h ⊢
              exact h
            · simp only [hy, if_false] at h ⊢
              exact hv y t h
        | some r =>
          cases heff : e.effect with
          | setsSlot b =>
            cases b <;> simp only [heff, AState.setVal,
              AState.joinProv] at h ⊢
            · by_cases hy : y = x
              · subst hy
                simp only [if_true] at h ⊢
                rcases h with ⟨hcond, rfl⟩ | ⟨hnil, hres, rfl⟩ |
                  ⟨⟨c, hc'⟩, rfl⟩
                · refine Or.inl ⟨?_, rfl⟩
                  rcases hcond with ⟨o, ho⟩ | hunk | ⟨hnil, hres⟩
                  · exact Or.inl ⟨o, hv r _ ho⟩
                  · exact Or.inr (Or.inl (hv r _ hunk))
                  · refine Or.inr (Or.inr ⟨?_, hres⟩)
                    rcases hnil with hnil | ⟨c, hc'⟩
                    · exact Or.inl (hv r _ hnil)
                    · exact Or.inr ⟨c, hv r _ hc'⟩
                · exact Or.inr (Or.inl ⟨hv r _ hnil, hres, rfl⟩)
                · exact Or.inr (Or.inr ⟨⟨c, hv r _ hc'⟩, rfl⟩)
              · simp only [hy, if_false] at h ⊢
                exact hv y t h
            · by_cases hy : y = x
              · subst hy
                simp only [if_true] at h ⊢
                exact hv r t h
              · simp only [hy, if_false] at h ⊢
                exact hv y t h
          | returnsNil =>
            simp only [heff, AState.setVal] at h ⊢
            by_cases hy : y = x
            · subst hy
              simp only [if_true] at h ⊢
              obtain ⟨⟨t', ht'⟩, rfl⟩ := h
              exact ⟨⟨t', hv r t' ht'⟩, rfl⟩
            · simp only [hy, if_false] at h ⊢
              exact hv y t h
          | unrelated =>
            by_cases hres : e.result = .none <;>
              simp only [heff, hres, if_true, if_false,
                AState.setVal] at h ⊢
            · by_cases hy : y = x
              · subst hy
                simp only [if_true] at h
              · simp only [hy, if_false] at h ⊢
                exact hv y t h
            · by_cases hy : y = x
              · subst hy
                simp only [if_true] at h ⊢
                obtain ⟨⟨t', ht'⟩, rfl⟩ := h
                exact ⟨⟨t', hv r t' ht'⟩, rfl⟩
              · simp only [hy, if_false] at h ⊢
                exact hv y t h
          | writes | logsDirectly | updatesInPlace =>
            simp only [heff, AState.setVal, AState.joinProv] at h ⊢
            by_cases hy : y = x
            · subst hy
              simp only [if_true] at h
            · simp only [hy, if_false] at h ⊢
              exact hv y t h
          | returnsSelf =>
            simp only [heff, AState.setVal] at h ⊢
            by_cases hy : y = x
            · subst hy
              simp only [if_true] at h ⊢
              exact hv r t h
            · simp only [hy, if_false] at h ⊢
              exact hv y t h
          | copiesSlot | dropsSlot | emptySlot | fromGlobal |
              returnsStored =>
            simp only [heff, AState.setVal, AState.joinProv] at h ⊢
            by_cases hy : y = x
            · subst hy
              simp only [if_true] at h ⊢
              rcases h with ⟨hcond, rfl⟩ | ⟨hnil, hres, rfl⟩ |
                ⟨⟨c, hc'⟩, rfl⟩
              · refine Or.inl ⟨?_, rfl⟩
                rcases hcond with ⟨o, ho⟩ | hunk | ⟨hnil, hres⟩
                · exact Or.inl ⟨o, hv r _ ho⟩
                · exact Or.inr (Or.inl (hv r _ hunk))
                · refine Or.inr (Or.inr ⟨?_, hres⟩)
                  rcases hnil with hnil | ⟨c, hc'⟩
                  · exact Or.inl (hv r _ hnil)
                  · exact Or.inr ⟨c, hv r _ hc'⟩
              · exact Or.inr (Or.inl ⟨hv r _ hnil, hres, rfl⟩)
              · exact Or.inr (Or.inr ⟨⟨c, hv r _ hc'⟩, rfl⟩)
            · simp only [hy, if_false] at h ⊢
              exact hv y t h
    | litCall param arg =>
      simp only [hop, AState.setVal] at h ⊢
      by_cases hy : y = param
      · subst hy
        simp only [if_true] at h ⊢
        exact hv arg t h
      · simp only [hy, if_false] at h ⊢
        by_cases hyx : y = x
        · subst hyx
          simp only [if_true] at h ⊢
          exact hv arg t h
        · simp only [hyx, if_false] at h ⊢
          exact hv y t h
    | root known =>
      cases known with
      | false =>
        simp only [hop] at h ⊢
        exact hv y t h
      | true =>
        simp only [hop, AState.setVal] at h ⊢
        by_cases hy : y = x
        · subst hy
          simp only [if_true] at h ⊢
          exact h
        · simp only [hy, if_false] at h ⊢
          exact hv y t h
    | store a' v =>
      simp only [hop, storeTokens_vals] at h ⊢
      exact hv y t h
    | load a' =>
      simp only [hop, AState.setCtx, AState.setVal] at h ⊢
      by_cases hy : y = x
      · subst hy
        simp only [if_true] at h ⊢
        rcases loadTokens_cases h with ⟨c, hc', hcell⟩ | ⟨hunk, rfl⟩
        · exact Or.inl ⟨c, hv a' _ hc', hc c t hcell⟩
        · refine Or.inr ⟨?_, rfl⟩
          rcases hunk with hunk | hnil
          · exact Or.inl (hv a' _ hunk)
          · exact Or.inr (hv a' _ hnil)
      · simp only [hy, if_false] at h ⊢
        exact hv y t h
    | mkClosure e =>
      simp only [hop, AState.setVal] at h ⊢
      by_cases hy : y = x
      · subst hy
        simp only [if_true] at h ⊢
        exact h
      · simp only [hy, if_false] at h ⊢
        exact hv y t h
    | _ =>
      simp only [hop] at h ⊢
      exact hv y t h

/-- A transfer's cells from a state whose values and cells are
below another's, and whose address tokens are exactly the
other's, are below that state's transfer cells: a strong store
in the smaller state is a weak store, joining the stored tokens,
in the larger, and a strong store in the larger is strong in the
smaller too, since the address holds its one address token
there. -/
theorem transfer_cells_subset {p : Prog} {s a : AState} {x : Nat}
    {c : ACell} {t : Token}
    (hv : ∀ v u, s.vals v u → a.vals v u)
    (hc : ∀ c' u, s.cells c' u → a.cells c' u)
    (haddr : ∀ v c', a.vals v (.addr c') → s.vals v (.addr c'))
    (hdefs : ∀ v, s.defs v → a.defs v)
    (h : (transfer p s x).cells c t) :
    (transfer p a x).cells c t := by
  unfold transfer at h ⊢
  cases hop : p.ops[x]? with
  | none =>
    simp only [hop] at h ⊢
    exact hc c t h
  | some op =>
    cases op with
    | unknown =>
      simp only [hop, AState.setCtx, AState.setVal] at h ⊢
      rcases havoc_cells_cases h with h | ⟨hw, rfl⟩
      · exact Or.inl (hc c t h)
      · refine Or.inr ⟨?_, rfl⟩
        rcases hw with ⟨c', hreach, hcover⟩ | hreach
        · exact Or.inl ⟨c', ReachTok_subset hv hc hdefs hreach, hcover⟩
        · exact Or.inr (ReachTok_subset hv hc hdefs hreach)
    | call ei recv fresh =>
      cases hcat : catalog[ei]? with
      | none =>
        simp only [hop, hcat, AState.setVal] at h ⊢
        rcases havoc_cells_cases h with h | ⟨hw, rfl⟩
        · exact Or.inl (hc c t h)
        · refine Or.inr ⟨?_, rfl⟩
          rcases hw with ⟨c', hreach, hcover⟩ | hreach
          · exact Or.inl ⟨c', ReachTok_subset hv hc hdefs hreach, hcover⟩
          · exact Or.inr (ReachTok_subset hv hc hdefs hreach)
      | some e =>
        simp only [hop, hcat] at h ⊢
        unfold callTransfer at h ⊢
        cases recv with
        | none =>
          cases he : e.recv with
          | none =>
            by_cases hmk : makesObject e = true <;>
              simp only [he, hmk, if_true, Bool.false_eq_true, if_false,
                AState.setVal, AState.joinProv] at h ⊢
            · rcases h with h | h
              · exact Or.inl (hc c t h)
              · exact Or.inr h
            · by_cases hres : e.result = .none <;>
                simp only [hres, if_true, if_false, AState.setVal] at h ⊢
              · exact hc c t h
              · exact hc c t h
          | _ =>
            simp only [he, AState.setVal] at h ⊢
            rcases havoc_cells_cases h with h | ⟨hw, rfl⟩
            · exact Or.inl (hc c t h)
            · refine Or.inr ⟨?_, rfl⟩
              rcases hw with ⟨c', hreach, hcover⟩ | hreach
              · exact Or.inl
                  ⟨c', ReachTok_subset hv hc hdefs hreach, hcover⟩
              · exact Or.inr (ReachTok_subset hv hc hdefs hreach)
        | some r =>
          cases heff : e.effect with
          | setsSlot b =>
            cases b <;> simp only [heff, AState.setVal,
              AState.joinProv] at h ⊢
            · rcases h with h | h
              · exact Or.inl (hc c t h)
              · exact Or.inr h
            · exact hc c t h
          | _ =>
            simp only [heff, AState.setVal, AState.joinProv] at h ⊢
            first
              | exact hc c t h
              | (rcases h with h | h
                 · exact Or.inl (hc c t h)
                 · exact Or.inr h)
              | (by_cases hres : e.result = .none <;>
                  simp only [hres, if_true, if_false] at h ⊢
                 · exact hc c t h
                 · exact hc c t h)
    | root known =>
      cases known with
      | true =>
        simp only [hop, AState.setVal] at h ⊢
        rcases h with h | ⟨hc', rfl⟩
        · exact Or.inl (hc c t h)
        · exact Or.inr ⟨hc', rfl⟩
      | false =>
        simp only [hop] at h ⊢
        exact hc c t h
    | store a' v =>
      simp only [hop] at h ⊢
      unfold storeTokens at h ⊢
      cases hstrong : strongStore p a' with
      | none =>
        simp only [hstrong] at h ⊢
        rcases h with h | ⟨c', hc', hcover, hvt⟩ | ⟨hunk, hvt⟩
        · exact Or.inl (hc c t h)
        · exact Or.inr (Or.inl ⟨c', hv a' _ hc', hcover, hv v t hvt⟩)
        · refine Or.inr (Or.inr ⟨?_, hv v t hvt⟩)
          rcases hunk with hunk | hnil
          · exact Or.inl (hv a' _ hunk)
          · exact Or.inr (hv a' _ hnil)
      | some c' =>
        simp only [hstrong] at h ⊢
        by_cases hs : c = c' ∧ ∀ u, s.vals a' u ↔ u = .addr c'
        · rw [if_pos hs] at h
          by_cases ha : c = c' ∧ ∀ u, a.vals a' u ↔ u = .addr c'
          · rw [if_pos ha]
            exact hv v t h
          · rw [if_neg ha]
            refine Or.inr (Or.inl ⟨c', ?_, ?_, hv v t h⟩)
            · exact hv a' _ ((hs.2 _).mpr rfl)
            · obtain ⟨rfl, -⟩ := hs
              exact cellCover_self p c
        · rw [if_neg hs] at h
          by_cases ha : c = c' ∧ ∀ u, a.vals a' u ↔ u = .addr c'
          · exfalso
            apply hs
            refine ⟨ha.1, fun u => ⟨fun hu => (ha.2 u).mp (hv a' u hu),
              fun hu => ?_⟩⟩
            subst hu
            exact haddr a' c' ((ha.2 _).mpr rfl)
          · rw [if_neg ha]
            rcases h with h | ⟨c'', hc'', hcover, hvt⟩ | ⟨hunk, hvt⟩
            · exact Or.inl (hc c t h)
            · exact Or.inr (Or.inl ⟨c'', hv a' _ hc'', hcover,
                hv v t hvt⟩)
            · refine Or.inr (Or.inr ⟨?_, hv v t hvt⟩)
              rcases hunk with hunk | hnil
              · exact Or.inl (hv a' _ hunk)
              · exact Or.inr (hv a' _ hnil)
    | _ =>
      simp only [hop, AState.setCtx, AState.setVal] at h ⊢
      exact hc c t h


theorem joinList_vals_subset {X Y : Point → AState} {pts : List Point}
    {y : Nat} {t : Token}
    (hsub : ∀ pt v u, (X pt).vals v u → (Y pt).vals v u)
    (h : (AState.joinList (pts.map X)).vals y t) :
    (AState.joinList (pts.map Y)).vals y t := by
  obtain ⟨s, hs, hst⟩ := joinList_vals_mem h
  obtain ⟨pt, hpt, rfl⟩ := List.mem_map.mp hs
  exact AState.le_joinList_of_mem (List.mem_map.mpr ⟨pt, hpt, rfl⟩)
    |>.1 y t (hsub pt y t hst)

theorem joinList_cells_subset {X Y : Point → AState} {pts : List Point}
    {c : ACell} {t : Token}
    (hsub : ∀ pt c' u, (X pt).cells c' u → (Y pt).cells c' u)
    (h : (AState.joinList (pts.map X)).cells c t) :
    (AState.joinList (pts.map Y)).cells c t := by
  obtain ⟨s, hs, hst⟩ := joinList_cells_mem h
  obtain ⟨pt, hpt, rfl⟩ := List.mem_map.mp hs
  exact AState.le_joinList_of_mem (List.mem_map.mpr ⟨pt, hpt, rfl⟩)
    |>.2.1 c t (hsub pt c t hst)

theorem joinList_defs_subset {X Y : Point → AState} {pts : List Point}
    {y : Nat}
    (hsub : ∀ pt v, (X pt).defs v → (Y pt).defs v)
    (h : (AState.joinList (pts.map X)).defs y) :
    (AState.joinList (pts.map Y)).defs y := by
  obtain ⟨s, hs, hst⟩ := joinList_defs_mem h
  obtain ⟨pt, hpt, rfl⟩ := List.mem_map.mp hs
  exact AState.le_joinList_of_mem (List.mem_map.mpr ⟨pt, hpt, rfl⟩)
    |>.2.2.2.2 y (hsub pt y hst)

theorem exitsJoin_vals_subset {p : Prog} {X Y : Point → AState}
    {bs : List Nat} {y : Nat} {t : Token}
    (hsub : ∀ pt v u, (X pt).vals v u → (Y pt).vals v u)
    (h : (exitsJoin p X bs).vals y t) :
    (exitsJoin p Y bs).vals y t := by
  obtain ⟨b, hb, hbt⟩ := exitsJoin_vals_mem h
  exact AState.le_joinList_of_mem (List.mem_map.mpr ⟨b, hb, rfl⟩)
    |>.1 y t (hsub (exitPoint p b) y t hbt)

theorem exitsJoin_cells_subset {p : Prog} {X Y : Point → AState}
    {bs : List Nat} {c : ACell} {t : Token}
    (hsub : ∀ pt c' u, (X pt).cells c' u → (Y pt).cells c' u)
    (h : (exitsJoin p X bs).cells c t) :
    (exitsJoin p Y bs).cells c t := by
  obtain ⟨b, hb, hbt⟩ := exitsJoin_cells_mem h
  exact AState.le_joinList_of_mem (List.mem_map.mpr ⟨b, hb, rfl⟩)
    |>.2.1 c t (hsub (exitPoint p b) c t hbt)

theorem exitsJoin_defs_subset {p : Prog} {X Y : Point → AState}
    {bs : List Nat} {y : Nat}
    (hsub : ∀ pt v, (X pt).defs v → (Y pt).defs v)
    (h : (exitsJoin p X bs).defs y) :
    (exitsJoin p Y bs).defs y := by
  unfold exitsJoin at h ⊢
  obtain ⟨s, hs, hst⟩ := joinList_defs_mem h
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hs
  exact AState.le_joinList_of_mem (List.mem_map.mpr ⟨b, hb, rfl⟩)
    |>.2.2.2.2 y (hsub (exitPoint p b) y hst)

theorem closureEntryState_vals_subset {p : Prog} {X Y : Point → AState}
    {e y : Nat} {t : Token}
    (hsub : ∀ pt v u, (X pt).vals v u → (Y pt).vals v u)
    (h : (closureEntryState p X e).vals y t) :
    (closureEntryState p Y e).vals y t := by
  unfold closureEntryState at h ⊢
  simp only [AState.join] at h ⊢
  rcases h with (h | h) | h
  · exact Or.inl (Or.inl (joinList_vals_subset hsub h))
  · by_cases hempty : (pointsOf p fun op => op == .deferFn e).isEmpty
    · simp only [hempty, if_true, AState.bot] at h
    · simp only [hempty, Bool.false_eq_true, if_false, AState.join] at h ⊢
      rcases h with h | h
      · exact Or.inl (Or.inr (Or.inl (exitsJoin_vals_subset hsub h)))
      · exact Or.inl (Or.inr (Or.inr (exitsJoin_vals_subset hsub h)))
  · by_cases hesc : p.escaping e
    · simp only [hesc, if_true] at h ⊢
      exact Or.inr (joinList_vals_subset hsub h)
    · simp only [hesc, Bool.false_eq_true, if_false, AState.bot] at h

theorem closureEntryState_cells_subset {p : Prog} {X Y : Point → AState}
    {e : Nat} {c : ACell} {t : Token}
    (hsub : ∀ pt c' u, (X pt).cells c' u → (Y pt).cells c' u)
    (h : (closureEntryState p X e).cells c t) :
    (closureEntryState p Y e).cells c t := by
  unfold closureEntryState at h ⊢
  simp only [AState.join] at h ⊢
  rcases h with (h | h) | h
  · exact Or.inl (Or.inl (joinList_cells_subset hsub h))
  · by_cases hempty : (pointsOf p fun op => op == .deferFn e).isEmpty
    · simp only [hempty, if_true, AState.bot] at h
    · simp only [hempty, Bool.false_eq_true, if_false, AState.join] at h ⊢
      rcases h with h | h
      · exact Or.inl (Or.inr (Or.inl (exitsJoin_cells_subset hsub h)))
      · exact Or.inl (Or.inr (Or.inr (exitsJoin_cells_subset hsub h)))
  · by_cases hesc : p.escaping e
    · simp only [hesc, if_true] at h ⊢
      exact Or.inr (joinList_cells_subset hsub h)
    · simp only [hesc, Bool.false_eq_true, if_false, AState.bot] at h

theorem closureEntryState_defs_subset {p : Prog} {X Y : Point → AState}
    {e y : Nat}
    (hsub : ∀ pt v, (X pt).defs v → (Y pt).defs v)
    (h : (closureEntryState p X e).defs y) :
    (closureEntryState p Y e).defs y := by
  unfold closureEntryState at h ⊢
  simp only [AState.join] at h ⊢
  rcases h with (h | h) | h
  · exact Or.inl (Or.inl (joinList_defs_subset hsub h))
  · by_cases hempty : (pointsOf p fun op => op == .deferFn e).isEmpty
    · simp only [hempty, if_true, AState.bot] at h
    · simp only [hempty, Bool.false_eq_true, if_false, AState.join] at h ⊢
      rcases h with h | h
      · exact Or.inl (Or.inr (Or.inl (exitsJoin_defs_subset hsub h)))
      · exact Or.inl (Or.inr (Or.inr (exitsJoin_defs_subset hsub h)))
  · by_cases hesc : p.escaping e
    · simp only [hesc, if_true] at h ⊢
      exact Or.inr (joinList_defs_subset hsub h)
    · simp only [hesc, Bool.false_eq_true, if_false, AState.bot] at h

theorem escapingWrites_vals_subset {p : Prog} {X Y : Point → AState}
    {y : Nat} {t : Token}
    (hsub : ∀ pt v u, (X pt).vals v u → (Y pt).vals v u)
    (h : (escapingWrites p X).vals y t) :
    (escapingWrites p Y).vals y t := by
  unfold escapingWrites at h ⊢
  exact exitsJoin_vals_subset hsub h

theorem escapingWrites_cells_subset {p : Prog} {X Y : Point → AState}
    {c : ACell} {t : Token}
    (hsub : ∀ pt c' u, (X pt).cells c' u → (Y pt).cells c' u)
    (h : (escapingWrites p X).cells c t) :
    (escapingWrites p Y).cells c t := by
  unfold escapingWrites at h ⊢
  exact exitsJoin_cells_subset hsub h

theorem escapingWrites_defs_subset {p : Prog} {X Y : Point → AState}
    {y : Nat}
    (hsub : ∀ pt v, (X pt).defs v → (Y pt).defs v)
    (h : (escapingWrites p X).defs y) :
    (escapingWrites p Y).defs y := by
  unfold escapingWrites at h ⊢
  exact exitsJoin_defs_subset hsub h

theorem enterBlock_vals_subset {p : Prog} {q b y : Nat}
    {s a : AState} {t : Token}
    (hv : ∀ v u, s.vals v u → a.vals v u)
    (h : (enterBlock p q b s).vals y t) :
    (enterBlock p q b a).vals y t := by
  unfold enterBlock at h ⊢
  cases hb : p.blocks[b]? with
  | none => simp only [hb, AState.bot] at h
  | some blk =>
    simp only [hb] at h ⊢
    by_cases hy : y ∈ blk.phis
    · simp only [hy, if_true] at h ⊢
      cases hop : p.ops[y]? with
      | none => simp only [hop] at h
      | some op =>
        cases op with
        | phi edges =>
          simp only [hop] at h ⊢
          cases hedges : edges[blk.preds.idxOf q]? with
          | none => simp only [hedges] at h
          | some c =>
            simp only [hedges] at h ⊢
            exact hv c t h
        | _ => simp only [hop] at h
    · simp only [hy, if_false] at h ⊢
      exact hv y t h

theorem enterBlock_cells_subset {p : Prog} {q b : Nat}
    {s a : AState} {c : ACell} {t : Token}
    (hc : ∀ c' u, s.cells c' u → a.cells c' u)
    (h : (enterBlock p q b s).cells c t) :
    (enterBlock p q b a).cells c t := by
  unfold enterBlock at h ⊢
  cases hb : p.blocks[b]? with
  | none => simp only [hb, AState.bot] at h
  | some blk =>
    simp only [hb] at h ⊢
    exact hc c t h

theorem enterBlock_defs_subset {p : Prog} {q b y : Nat}
    {s a : AState}
    (hdefs : ∀ v, s.defs v → a.defs v)
    (h : (enterBlock p q b s).defs y) :
    (enterBlock p q b a).defs y := by
  unfold enterBlock at h ⊢
  cases hb : p.blocks[b]? with
  | none => simp only [hb, AState.bot] at h
  | some blk =>
    simp only [hb] at h ⊢
    by_cases hy : y ∈ blk.phis
    · simp only [hy, if_true] at h ⊢
      cases hop : p.ops[y]? with
      | none => simp only [hop] at h
      | some op =>
        cases op with
        | phi edges =>
          simp only [hop] at h ⊢
          cases hedges : edges[blk.preds.idxOf q]? with
          | none => simp only [hedges] at h
          | some c =>
            simp only [hedges] at h ⊢
            exact hdefs c h
        | _ => simp only [hop] at h
    · simp only [hy, if_false] at h ⊢
      exact hdefs y h


theorem transfer_defs_subset {p : Prog} {s a : AState} {x y : Nat}
    (hdefs : ∀ v, s.defs v → a.defs v)
    (h : (transfer p s x).defs y) :
    (transfer p a x).defs y := by
  rcases transfer_defs_cases h with h | rfl | ⟨param, arg, hop, rfl⟩
  · exact transfer_defs_of (hdefs y h)
  · unfold transfer at h ⊢
    cases hop : p.ops[y]? with
    | none =>
      simp only [hop] at h ⊢
      exact hdefs y h
    | some op =>
      cases op with
      | call ei recv fresh =>
        cases hcat : catalog[ei]? with
        | none =>
          simp only [hop, hcat, AState.setVal]
          exact Or.inr trivial
        | some e =>
          simp only [hop, hcat]
          unfold callTransfer
          cases recv with
          | none =>
            cases he : e.recv with
            | none =>
              by_cases hmk : makesObject e = true
              · simp only [he, hmk, if_true, AState.setVal,
                  AState.joinProv]
                exact Or.inr trivial
              · by_cases hres : e.result = .none <;>
                  simp only [he, hmk, Bool.false_eq_true, if_false, hres,
                    if_true, AState.setVal]
                · exact Or.inr trivial
                · exact Or.inr trivial
            | _ =>
              simp only [he, AState.setVal, havoc]
              exact Or.inr trivial
          | some r =>
            cases heff : e.effect with
            | setsSlot b =>
              cases b <;> simp only [heff, AState.setVal,
                AState.joinProv]
              · exact Or.inr trivial
              · exact Or.inr trivial
            | unrelated =>
              by_cases hres : e.result = .none <;>
                simp only [heff, hres, if_true, if_false, AState.setVal]
              · exact Or.inr trivial
              · exact Or.inr trivial
            | _ =>
              simp only [heff, AState.setVal, AState.joinProv]
              exact Or.inr trivial
      | litCall param arg =>
        simp only [hop, AState.setVal]
        exact Or.inr (Or.inl trivial)
      | root known =>
        cases known <;> simp only [hop, AState.setVal]
        · exact Or.inr trivial
        · exact Or.inr trivial
      | _ =>
        dsimp only [transfer] at ⊢
        simp only [hop, AState.setCtx, AState.setVal]
        first
          | exact Or.inr trivial
          | exact Or.inr rfl
          | exact Or.inl rfl
  · unfold transfer
    simp only [hop, AState.setVal]
    exact Or.inr (Or.inr trivial)

/-- The values of the transfer before a point are in the abstract
state after it, with no receiver-token hypothesis: a result
token's condition reads a token of the state before, which every
pre-fixpoint holds there. -/
theorem sequential_vals_le_abstractStates {p : Prog} {b i x y : Nat}
    {t : Token} (hx : (instrsOf p b)[i]? = some x)
    (h : (transfer p (abstractStates p (b, i)) x).vals y t) :
    (abstractStates p (b, i + 1)).vals y t :=
  component_le_abstractStates
    (comp := fun X => { AState.bot with
      vals := (transfer p (X (b, i)) x).vals })
    (fun X hX => ⟨fun v u hu => transfer_vals_subset
        (abstractStates_le_preFix hX (b, i) |>.1)
        (abstractStates_le_preFix hX (b, i) |>.2.1) hu,
      fun c u hu => False.elim hu,
      fun o q hq => False.elim hq,
      fun v k hk => False.elim hk,
      fun v hv => False.elim hv⟩)
    (fun X => ⟨fun v u hu => sequential_le_flow hx |>.1 v u hu,
      fun c u hu => False.elim hu,
      fun o q hq => False.elim hq,
      fun v k hk => False.elim hk,
      fun v hv => False.elim hv⟩) |>.1 y t h

theorem sequential_defs_le_abstractStates {p : Prog} {b i x y : Nat}
    (hx : (instrsOf p b)[i]? = some x)
    (h : (transfer p (abstractStates p (b, i)) x).defs y) :
    (abstractStates p (b, i + 1)).defs y :=
  component_le_abstractStates
    (comp := fun X => { AState.bot with
      defs := (transfer p (X (b, i)) x).defs })
    (fun X hX => ⟨fun v u hu => False.elim hu,
      fun c u hu => False.elim hu,
      fun o q hq => False.elim hq,
      fun v k hk => False.elim hk,
      fun v hv => transfer_defs_subset
        (abstractStates_le_preFix hX (b, i) |>.2.2.2.2) hv⟩)
    (fun X => ⟨fun v u hu => False.elim hu,
      fun c u hu => False.elim hu,
      fun o q hq => False.elim hq,
      fun v k hk => False.elim hk,
      fun v hv => sequential_le_flow hx |>.2.2.2.2 v hv⟩)
    |>.2.2.2.2 y h

theorem enterBlock_le_abstractStates_of_pred {p : Prog} {q b : Nat}
    (hq : q ∈ ((p.blocks[b]?).map (·.preds)).getD []) :
    (enterBlock p q b (abstractStates p (exitPoint p q))).le
      (abstractStates p (b, 0)) :=
  component_le_abstractStates
    (comp := fun X => enterBlock p q b (X (exitPoint p q)))
    (fun X hX => enterBlock_mono
      (abstractStates_le_preFix hX (exitPoint p q)))
    (fun X => AState.le_trans
      (AState.le_joinList_of_mem (List.mem_map.mpr ⟨q, hq, rfl⟩))
      (entry_le_flow p X b))




/-! ## Holder transport to a larger abstract state

A holder whose tokens only grow, in a state whose provenance only
grows, keeps what the invariant says of it, where every object
token it held had a provenance in the smaller state: a silent
token there was silent before. This is the transport an entry, a
closure entry and a return use, where the component state is below
the point's; a sequential step, whose transfer may replace a
provenance, discharges the provenance hypothesis from the
receiver's token instead. The token a holder is judged by may have
been gained by the join, an alias of the exception it held; the
exception is then that alias, which a strong update on the
exception still makes fine, the holder holding its latest
instance. -/

theorem Inv.holderFine_of_le {p : Prog} {s : CState} (h : Inv p s)
    {a' : AState} (hle : ∀ o q, h.a.prov o q → a'.prov o q)
    (hprov : ∀ w T, Holder p h.R s h.a w T → ∀ except,
      SilentExcept a' T except → ∀ o, T (.obj o) → ∃ q, h.a.prov o q)
    {w : CVal} {T T' : AVal} (hholder : Holder p h.R s h.a w T)
    (hsub : ∀ t, T t → T' t)
    (htokexists : ∃ tok, T tok ∧ ValToken p h.R s.iv w tok)
    {except : AObj} (hsil : SilentExcept a' T' except)
    {o : Nat} {bobj : AObj} (hw : w = .obj o)
    (htok : T' (.obj bobj))
    (hval : ValToken p h.R s.iv w (.obj bobj)) :
    LoggedFineObj s o ∨
      ((bobj = except ∨ mayAlias p bobj except = true) ∧
        ¬ TokenSilent a' (.obj except) ∧
        h.R o except) := by
  have hsil0 : SilentExcept h.a T except :=
    SilentExcept.of_le hle hsub (hprov w T hholder except
      (hsil.subset hsub)) hsil
  obtain ⟨tok, htok0, hval0⟩ := htokexists
  cases tok with
  | obj bobj' =>
    rcases h.holderFine w T hholder except hsil0 o bobj' hw htok0 hval0
      with hfine | ⟨-, hnotsil, hR⟩
    · exact Or.inl hfine
    · refine Or.inr ⟨?_, ?_, hR⟩
      · rcases h.aliasComplete o bobj except (by rw [hw] at hval; exact hval) hR with rfl | halias
        · exact Or.inl rfl
        · exact Or.inr halias
      · intro hsil'
        exact hnotsil (tokenSilent_of_le
          (fun q hq => hle except q hq) (h.provAll except) hsil')
  | nil =>
    rw [hw] at hval0
    cases hval0
  | unknown =>
    rcases hsil0 .unknown htok0 with hEq | hsil'
    · cases hEq
    · cases hsil'
  | addr c =>
    rcases hsil0 (.addr c) htok0 with hEq | hsil'
    · cases hEq
    · cases hsil'

theorem Inv.exceptionLatest_of_le {p : Prog} {s : CState}
    (h : Inv p s) {a' : AState}
    (hle : ∀ o q, h.a.prov o q → a'.prov o q)
    (hprov : ∀ w T, Holder p h.R s h.a w T → ∀ except,
      SilentExcept a' T except → ∀ o, T (.obj o) → ∃ q, h.a.prov o q)
    {w : CVal} {T T' : AVal} (hholder : Holder p h.R s h.a w T)
    (hsub : ∀ t, T t → T' t)
    (htokexists : ∃ tok, T tok ∧ ValToken p h.R s.iv w tok)
    {except : AObj} (hsil : SilentExcept a' T' except)
    (hnotsil : ¬ TokenSilent a' (.obj except))
    {o : Nat} (hw : w = .obj o)
    (hval : ValToken p h.R s.iv w (.obj except))
    (hstrong : StrongAObj p except) :
    LoggedFineObj s o ∨
    (∃ x, except = .site x ∧ h.ghost.latest x = some o ∧
      ∀ e, (∃ b ∈ bodyBlocks p e, x ∈ instrsOf p b) →
        h.ghost.instEpoch o = h.ghost.allocEpoch x ∧
        h.ghost.allocEpoch x ≤ h.ghost.epoch e ∧
        HolderPlace p h.R s w) ∨
    (∃ origin ty, except = .unknown origin ty) ∨
    a'.prov except .unknown := by
  have hsil0 : SilentExcept h.a T except :=
    SilentExcept.of_le hle hsub (hprov w T hholder except
      (hsil.subset hsub)) hsil
  obtain ⟨tok, htok0, hval0⟩ := htokexists
  cases tok with
  | obj bobj' =>
    rcases h.holderFine w T hholder except hsil0 o bobj' hw htok0 hval0
      with hfine | ⟨-, -, hR⟩
    · exact Or.inl hfine
    · by_cases hsil_except : TokenSilent h.a (.obj except)
      · refine Or.inl (h.alpha.2.2.1 w T hholder ?_ o bobj' hw
          htok0 hval0)
        intro t ht
        rcases hsil0 t ht with rfl | hsil_t
        · exact hsil_except
        · exact hsil_t
      · rcases h.exceptionLatest w T hholder except hsil0
            hsil_except o hw hval hstrong with
          hfine | hsite | hunk | hprov_unknown
        · exact Or.inl hfine
        · exact Or.inr (Or.inl hsite)
        · exact Or.inr (Or.inr (Or.inl hunk))
        · exact Or.inr (Or.inr (Or.inr
            (hle except .unknown hprov_unknown)))
  | nil =>
    rw [hw] at hval0
    cases hval0
  | unknown =>
    rcases hsil0 .unknown htok0 with hEq | hsil'
    · cases hEq
    · cases hsil'
  | addr c =>
    rcases hsil0 (.addr c) htok0 with hEq | hsil'
    · cases hEq
    · cases hsil'

/-- A holder in any written cell holds a token of its value. -/
theorem Inv.holder2_token_exists {p : Prog} {s : CState}
    (h : Inv p s) {w : CVal} {T : AVal}
    (hholder : Holder2 p h.R s h.a w T) :
    ∃ tok, T tok ∧ ValToken p h.R s.iv w tok := by
  cases hholder with
  | env hdefs _ =>
    obtain ⟨t, ht, ha⟩ := h.alpha.1 _ hdefs
    exact ⟨t, ha, ht⟩
  | cell hR hpath hcell =>
    rename_i cc inst path
    obtain ⟨t, ht, ha⟩ :=
      (h.alphaCellsToken inst path cc.obj cc.path hR hpath).1 _
        hcell
    exact ⟨t, ha, ht⟩
  | frame hf hdefs _ =>
    obtain ⟨t, ht, ha⟩ := ((h.frameVals _ hf).2.2.2.1 _ hdefs).1
    exact ⟨t, ha, ht⟩
  | defer hd hdefs hr =>
    rename_i d v known
    obtain ⟨m, hm, -, hshape⟩ := h.deferShape _ hd
    obtain ⟨-, known', inst, hr', henv, hR⟩ := hshape _ hdefs
    rw [hr] at hr'
    cases hr'
    refine ⟨.addr ⟨rootObj v known, []⟩, ?_, ?_⟩
    · apply (closed_abstractStates p _).1
      show derivedVals p _ v _
      unfold derivedVals rootObj
      cases known <;> simp [hr]
    · rw [henv]
      exact ⟨hR, PathCorr.nil⟩
  | snap hdefs hm henv hdefs' hr =>
    rename_i m e v env defs known
    obtain ⟨env', defs', henv', hshape⟩ := h.snapShape _ _ hm hdefs
    rw [henv] at henv'
    cases henv'
    obtain ⟨-, -, known', inst, hr', henvv, hR⟩ := hshape _ hdefs'
    rw [hr] at hr'
    cases hr'
    refine ⟨.addr ⟨rootObj v known, []⟩, ?_, ?_⟩
    · apply (closed_abstractStates p _).1
      show derivedVals p _ v _
      unfold derivedVals rootObj
      cases known <;> simp [hr]
    · rw [henvv]
      exact ⟨hR, PathCorr.nil⟩

theorem Inv.holderFine2_of_le {p : Prog} {s : CState} (h : Inv p s)
    {a' : AState} (hle : ∀ o q, h.a.prov o q → a'.prov o q)
    (hprov : ∀ w T, Holder2 p h.R s h.a w T → ∀ except,
      SilentExcept a' T except → ∀ o, T (.obj o) → ∃ q, h.a.prov o q)
    {w : CVal} {T T' : AVal} (hholder : Holder2 p h.R s h.a w T)
    (hsub : ∀ t, T t → T' t)
    (htokexists : ∃ tok, T tok ∧ ValToken p h.R s.iv w tok)
    {except : AObj} (hsil : SilentExcept a' T' except)
    {o : Nat} {bobj : AObj} (hw : w = .obj o)
    (htok : T' (.obj bobj))
    (hval : ValToken p h.R s.iv w (.obj bobj)) :
    LoggedFineObj s o ∨
      ((bobj = except ∨ mayAlias p bobj except = true) ∧
        ¬ TokenSilent a' (.obj except) ∧
        h.R o except) := by
  have hsil0 : SilentExcept h.a T except :=
    SilentExcept.of_le hle hsub (hprov w T hholder except
      (hsil.subset hsub)) hsil
  obtain ⟨tok, htok0, hval0⟩ := htokexists
  cases tok with
  | obj bobj' =>
    rcases h.holderFine2 w T hholder except hsil0 o bobj' hw htok0
        hval0 with hfine | ⟨-, hnotsil, hR⟩
    · exact Or.inl hfine
    · refine Or.inr ⟨?_, ?_, hR⟩
      · rcases h.aliasComplete o bobj except
            (by rw [hw] at hval; exact hval) hR with rfl | halias
        · exact Or.inl rfl
        · exact Or.inr halias
      · intro hsil'
        exact hnotsil (tokenSilent_of_le
          (fun q hq => hle except q hq) (h.provAll except) hsil')
  | nil =>
    rw [hw] at hval0
    cases hval0
  | unknown =>
    rcases hsil0 .unknown htok0 with hEq | hsil'
    · cases hEq
    · cases hsil'
  | addr c =>
    rcases hsil0 (.addr c) htok0 with hEq | hsil'
    · cases hEq
    · cases hsil'

theorem Inv.exceptionLatest2_of_le {p : Prog} {s : CState}
    (h : Inv p s) {a' : AState}
    (hle : ∀ o q, h.a.prov o q → a'.prov o q)
    (hprov : ∀ w T, Holder2 p h.R s h.a w T → ∀ except,
      SilentExcept a' T except → ∀ o, T (.obj o) → ∃ q, h.a.prov o q)
    {w : CVal} {T T' : AVal} (hholder : Holder2 p h.R s h.a w T)
    (hsub : ∀ t, T t → T' t)
    (htokexists : ∃ tok, T tok ∧ ValToken p h.R s.iv w tok)
    {except : AObj} (hsil : SilentExcept a' T' except)
    (hnotsil : ¬ TokenSilent a' (.obj except))
    {o : Nat} (hw : w = .obj o)
    (hval : ValToken p h.R s.iv w (.obj except))
    (hstrong : StrongAObj p except) :
    LoggedFineObj s o ∨
    (∃ x, except = .site x ∧ h.ghost.latest x = some o ∧
      ∀ e, (∃ b ∈ bodyBlocks p e, x ∈ instrsOf p b) →
        h.ghost.instEpoch o = h.ghost.allocEpoch x ∧
        h.ghost.allocEpoch x ≤ h.ghost.epoch e ∧
        HolderPlace p h.R s w) ∨
    (∃ origin ty, except = .unknown origin ty) ∨
    a'.prov except .unknown := by
  have hsil0 : SilentExcept h.a T except :=
    SilentExcept.of_le hle hsub (hprov w T hholder except
      (hsil.subset hsub)) hsil
  obtain ⟨tok, htok0, hval0⟩ := htokexists
  cases tok with
  | obj bobj' =>
    rcases h.holderFine2 w T hholder except hsil0 o bobj' hw htok0
        hval0 with hfine | ⟨-, -, hR⟩
    · exact Or.inl hfine
    · by_cases hsil_except : TokenSilent h.a (.obj except)
      · have hsil_cap : SilentExcept h.a T bobj' := by
          intro t ht
          rcases hsil0 t ht with rfl | hsil_t
          · exact Or.inr hsil_except
          · exact Or.inr hsil_t
        rcases h.holderFine2 w T hholder bobj' hsil_cap o bobj' hw
            htok0 hval0 with hfine | ⟨-, hnotsil', -⟩
        · exact Or.inl hfine
        · exfalso
          apply hnotsil'
          rcases hsil0 (.obj bobj') htok0 with hEq | hsil_t
          · cases hEq
            exact hsil_except
          · exact hsil_t
      · rcases h.exceptionLatest2 w T hholder except hsil0
            hsil_except o hw hval hstrong with
          hfine | hsite | hunk | hprov_unknown
        · exact Or.inl hfine
        · exact Or.inr (Or.inl hsite)
        · exact Or.inr (Or.inr (Or.inl hunk))
        · exact Or.inr (Or.inr (Or.inr
            (hle except .unknown hprov_unknown)))
  | nil =>
    rw [hw] at hval0
    cases hval0
  | unknown =>
    rcases hsil0 .unknown htok0 with hEq | hsil'
    · cases hEq
    · cases hsil'
  | addr c =>
    rcases hsil0 (.addr c) htok0 with hEq | hsil'
    · cases hEq
    · cases hsil'

theorem Inv.provNonempty_of_le {p : Prog} {s : CState} (h : Inv p s)
    {a' : AState} (hle : h.a.le a')
    {w : CVal} {T : AVal} (hholder : Holder p h.R s h.a w T)
    {o : Nat} {aobj : AObj} (hw : w = .obj o) (htok : T (.obj aobj))
    (hval : ValToken p h.R s.iv w (.obj aobj)) :
    ∃ q, a'.prov aobj q := by
  obtain ⟨q, hq⟩ := h.provNonempty w T aobj hholder o hw htok hval
  exact ⟨q, hle.2.2.1 aobj q hq⟩

theorem Inv.holderReach_of_le {p : Prog} {s : CState} (h : Inv p s)
    {a' : AState} {T' : AVal}
    (hreach : ∀ t, T' t → HolderReachTok p a' T' t)
    {t : Token} (ht : T' t) :
    HolderReachTok p a' T' t :=
  hreach t ht



/-! ## Transport of the invariant to a larger abstract state

Where a step changes neither the heap nor the relation, and every
holder of the new state was a holder of the old with fewer tokens,
the invariant transports: silent holders by `holderFine_of_le`,
the exception by `exceptionLatest_of_le`, reachability by
`holderReach_of_le`. What a step must still show is listed: the
holder origin, with a token the holder held, the reachability and
provenance of tokens the join gained, values, definedness, the
address and root cell readings, the shapes, the ghost, the unique
address holder and the chain receiver. An entry, a closure entry
and a return discharge these from their flow component; a
sequential step whose transfer writes no provenance or cell does
too. -/

/-- A holder a step makes, whose silent tokens log fine or are the
exception directly: a closure, a variable's address, an object a
call makes. No holder of the old state held the value. -/
def HolderDirect (p : Prog) (R : Nat → AObj → Prop) (s' : CState)
    (a' : AState) (ghost' : Ghost) (w : CVal) (T' : AVal) : Prop :=
  (∀ except, SilentExcept a' T' except → ∀ o bobj, w = .obj o →
    T' (.obj bobj) → ValToken p R s'.iv w (.obj bobj) →
    LoggedFineObj s' o ∨
      ((bobj = except ∨ mayAlias p bobj except = true) ∧
        ¬ TokenSilent a' (.obj except) ∧
        R o except)) ∧
  (∀ except, SilentExcept a' T' except →
    ¬ TokenSilent a' (.obj except) →
    ∀ o, w = .obj o → ValToken p R s'.iv w (.obj except) →
    StrongAObj p except →
    LoggedFineObj s' o ∨
    (∃ x, except = .site x ∧ ghost'.latest x = some o ∧
      ∀ e, (∃ b ∈ bodyBlocks p e, x ∈ instrsOf p b) →
        ghost'.instEpoch o = ghost'.allocEpoch x ∧
        ghost'.allocEpoch x ≤ ghost'.epoch e ∧
        HolderPlace p R s' w) ∨
    (∃ origin ty, except = .unknown origin ty) ∨
    a'.prov except .unknown)

theorem Inv.transport {p : Prog} {s s' : CState} (h : Inv p s)
    {ghost' : Ghost} {a' : AState}
    (hle : ∀ o q, h.a.prov o q → a'.prov o q)
    (hheap : ∀ o, LoggedFineObj s' o ↔ LoggedFineObj s o)
    (hiv : s'.iv = s.iv)
    (halphaPoint : a' = abstractStates p (s'.blk, s'.idx) ∨
      ((instrsOf p s'.blk)[s'.idx]? = none ∧ p.succsOf s'.blk = [] ∧
        s'.frames = [] ∧ s'.defers ≠ [] ∧
        a' = (abstractStates p (s'.blk, s'.idx)).join
          (exitsJoin p (abstractStates p)
            ((closureEntries p).flatMap (bodyBlocks p)))))
    (ha_le : a'.le (abstractStates p (s'.blk, s'.idx)) ∨
      ((instrsOf p s'.blk)[s'.idx]? = none ∧ p.succsOf s'.blk = [] ∧
        s'.frames = [] ∧ s'.defers ≠ [] ∧
        a'.le ((abstractStates p (s'.blk, s'.idx)).join
          (exitsJoin p (abstractStates p)
            ((closureEntries p).flatMap (bodyBlocks p))))))
    (hclosed : Closed p a')
    (hpointValid : s'.blk < p.blocks.length ∧
      s'.idx ≤ (instrsOf p s'.blk).length)
    (hrootRel : ∀ r known inst, p.ops[r]? = some (.root known) →
      s'.defs r → s'.env r = .addr inst [] → h.R inst (rootObj r known))
    (hdefsOperandOK : ∀ v, s'.defs v → operandOK p s'.blk v)
    (hdefsShape : ∀ v, s'.defs v →
      (∀ b k, p.ops[v]? ≠ some (.fieldAddr b k)) ∧
      (∀ b ix, p.ops[v]? ≠ some (.indexAddr b ix)))
    (hdefsOrigin : ∀ v, s'.defs v → DefsOrigin p s'.blk v)
    (hsnapShape : ∀ m e, p.ops[m]? = some (Op.mkClosure e) → s'.defs m →
      ∃ env defs, s'.env m = .closure e env defs ∧
        ∀ v, defs v → capturedBy p e v = true ∧ s'.defs v ∧
          ∃ known inst, p.ops[v]? = some (.root known) ∧
            env v = .addr inst [] ∧ h.R inst (rootObj v known))
    (hdeferShape : ∀ d ∈ s'.defers, ∃ m : Nat,
      p.ops[m]? = some (Op.mkClosure d.1) ∧
      (∃ b i x : Nat, (instrsOf p b)[i]? = some x ∧
        p.ops[x]? = some (Op.deferFn d.1)) ∧
      ∀ v, d.2.2 v → capturedBy p d.1 v = true ∧
        ∃ known inst, p.ops[v]? = some (.root known) ∧
          d.2.1 v = .addr inst [] ∧ h.R inst (rootObj v known))
    (hframeVals : ∀ f ∈ s'.frames,
      f.blk < p.blocks.length ∧ f.idx ≤ (instrsOf p f.blk).length ∧
      (∀ o, ∃ q, (abstractStates p (f.blk, f.idx)).prov o q) ∧
      (∀ v, f.defs v →
        (∃ t, ValToken p h.R s'.iv (f.env v) t ∧
          (abstractStates p (f.blk, f.idx)).vals v t) ∧
        (abstractStates p (f.blk, f.idx)).defs v ∧
        operandOK p f.blk v ∧
        (∀ b k, p.ops[v]? ≠ some (.fieldAddr b k)) ∧
        (∀ b ix, p.ops[v]? ≠ some (.indexAddr b ix))) ∧
      (∀ m e, p.ops[m]? = some (Op.mkClosure e) → f.defs m →
        ∃ env defs, f.env m = .closure e env defs ∧
          ∀ v, defs v → capturedBy p e v = true ∧ f.defs v ∧
            ∃ known inst, p.ops[v]? = some (.root known) ∧
              env v = .addr inst [] ∧ h.R inst (rootObj v known)) ∧
      (∀ v, f.defs v → DefsOrigin p f.blk v))
    (hframePersist : ∀ f ∈ s'.frames, ∀ v, f.defs v →
      a'.defs v ∧ ∀ t, (abstractStates p (f.blk, f.idx)).vals v t →
        a'.vals v t)
    (hframeOriginValid : ∀ f ∈ s'.frames, FrameOriginValid p f)
    (htopBody : ∀ f rest, s'.frames = f :: rest →
      s'.blk ∈ bodyBlocks p f.origin.entry)
    (hstackBody : ∀ f g rest, s'.frames = f :: g :: rest →
      f.blk ∈ bodyBlocks p g.origin.entry)
    (hexecBefore : ∀ pt, ghost'.exec pt → Before p pt s')
    (hallocExec : ∀ x inst, h.R inst (.site x) →
      ∃ pt, ghost'.exec pt ∧ (instrsOf p pt.1)[pt.2]? = some x)
    (hlatestRel : ∀ x inst, ghost'.latest x = some inst →
      h.R inst (.site x))
    (hchainLatest : ∀ r x, chainOrigin p p.ops.length r = some x →
      strongObject p x = true →
      s'.defs r → ∀ o, s'.env r = .obj o → ghost'.latest x = some o)
    (hprovAll : ∀ o, ∃ q, a'.prov o q)
    (hfuncRegion : s'.frames = [] → p.cloOf s'.blk = false)
    (hframeRegion : ∀ f, s'.frames = [f] → p.cloOf f.blk = false)
    (hrootHolderDefs : ∀ r known, p.ops[r]? = some (.root known) →
      (∃ inst, (s'.defs r ∧ s'.env r = .addr inst []) ∨
        (∃ f ∈ s'.frames, f.defs r ∧ f.env r = .addr inst []) ∨
        (∃ d ∈ s'.defers, d.2.2 r ∧ d.2.1 r = .addr inst []) ∨
        (∃ m e env defs, s'.defs m ∧
          p.ops[m]? = some (Op.mkClosure e) ∧
          s'.env m = .closure e env defs ∧ defs r ∧
          env r = .addr inst [])) →
      a'.defs r)
    (horigin : ∀ w T', Holder p h.R s' a' w T' →
      ((∃ T, Holder p h.R s h.a w T ∧ (∀ t, T t → T' t) ∧
        (∃ tok, T tok ∧ ValToken p h.R s.iv w tok)) ∨
        HolderDirect p h.R s' a' ghost' w T') ∧
        (∀ a₁ : AState,
          (SilentCapable a₁ T' ∨ (∃ except, SilentExcept a₁ T' except) ∨
            AddressOnly T') →
          ∀ t, T' t → HolderReachTok p a' T' t) ∧
        (∀ a₁ : AState,
          (SilentCapable a₁ T' ∨ (∃ except, SilentExcept a₁ T' except) ∨
            AddressOnly T') →
          ∀ o, T' (.obj o) → ∃ q, a'.prov o q) ∧
        (∀ o bobj, T' (.obj bobj) → w = .obj o →
          ValToken p h.R s'.iv w (.obj bobj) → ∃ q, a'.prov bobj q))
    (halphaVals : ∀ v, s'.defs v →
      ∃ t, ValToken p h.R s'.iv (s'.env v) t ∧ a'.vals v t)
    (halphaDefs : ∀ v, s'.defs v → a'.defs v)
    (halphaAddress : ∀ w T, Holder p h.R s' a' w T → AddressOnly T →
      ∀ inst path, w = .addr inst path →
      ∃ o path', T (.addr ⟨o, path'⟩) ∧
        ValToken p h.R s'.iv w (.addr ⟨o, path'⟩) ∧
        (∀ v, s'.cells (inst, path) = some v →
          ∃ t, ValToken p h.R s'.iv v t ∧ a'.cells ⟨o, path'⟩ t) ∧
        (s'.cells (inst, path) = none →
          a'.cells ⟨o, path'⟩ .nil ∨ a'.cells ⟨o, path'⟩ .unknown))
    (halphaRoot : ∀ r known inst, p.ops[r]? = some (.root known) →
      s'.defs r → s'.env r = .addr inst [] → h.R inst (rootObj r known) →
      ∀ path path', PathCorr s'.iv path path' →
      (∀ v, s'.cells (inst, path) = some v →
        ∃ t, ValToken p h.R s'.iv v t ∧
          a'.cells ⟨rootObj r known, path'⟩ t) ∧
      (s'.cells (inst, path) = none →
        a'.cells ⟨rootObj r known, path'⟩ .nil ∨
          a'.cells ⟨rootObj r known, path'⟩ .unknown))
    (halphaCells : ∀ inst path o path', h.R inst o →
      PathCorr s'.iv path path' →
      ∀ w T path₀, Holder2 p h.R s' a' w T → w = .addr inst path₀ →
      (∃ o' path'', T (.addr ⟨o', path''⟩) ∧ h.R inst o' ∧
        (∀ v, s'.cells (inst, path) = some v →
          ∃ t, ValToken p h.R s'.iv v t ∧ a'.cells ⟨o, path'⟩ t) ∧
        (s'.cells (inst, path) = none →
          a'.cells ⟨o, path'⟩ .nil ∨ a'.cells ⟨o, path'⟩ .unknown)) ∨
      (T .unknown ∧
        (∀ v, s'.cells (inst, path) = some v →
          ∃ t, ValToken p h.R s'.iv v t ∧
            (a'.cells ⟨o, path'⟩ t ∨ t = .unknown)) ∧
        (s'.cells (inst, path) = none →
          a'.cells ⟨o, path'⟩ .nil ∨ a'.cells ⟨o, path'⟩ .unknown ∨
            True)))
    (hprovPoint : ∀ w T, Holder p h.R s' a' w T → ∀ a₁ : AState,
      (SilentCapable a₁ T ∨ (∃ except, SilentExcept a₁ T except) ∨
        AddressOnly T) →
      (∀ v, operandOK p s'.blk v → s'.defs v → w = s'.env v →
        ∀ o, (abstractStates p (s'.blk, s'.idx)).vals v (.obj o) →
          ∃ q, (abstractStates p (s'.blk, s'.idx)).prov o q) ∧
      (∀ c inst path, LoadableCell p h.R s' inst c → h.R inst c.obj →
        PathCorr s'.iv path c.path → s'.cells (inst, path) = some w →
        ∀ o, (abstractStates p (s'.blk, s'.idx)).cells c (.obj o) →
          ∃ q, (abstractStates p (s'.blk, s'.idx)).prov o q))
    (hholderFineCurrent :
      ((instrsOf p s'.blk)[s'.idx]? = none ∧ p.succsOf s'.blk = [] ∧
        s'.frames = [] ∧ s'.defers ≠ [] ∧
        a' = (abstractStates p (s'.blk, s'.idx)).join
          (exitsJoin p (abstractStates p)
            ((closureEntries p).flatMap (bodyBlocks p)))) →
      ∀ v, s'.defs v → operandOK p s'.blk v → ∀ except,
        SilentExcept a' ((abstractStates p (s'.blk, s'.idx)).vals v)
          except →
        ∀ o bobj, s'.env v = .obj o →
        (abstractStates p (s'.blk, s'.idx)).vals v (.obj bobj) →
        ValToken p h.R s'.iv (s'.env v) (.obj bobj) →
        LoggedFineObj s' o ∨
          ((bobj = except ∨ mayAlias p bobj except = true) ∧
            ¬ TokenSilent a' (.obj except) ∧ h.R o except))
    (hexceptionLatestCurrent :
      ((instrsOf p s'.blk)[s'.idx]? = none ∧ p.succsOf s'.blk = [] ∧
        s'.frames = [] ∧ s'.defers ≠ [] ∧
        a' = (abstractStates p (s'.blk, s'.idx)).join
          (exitsJoin p (abstractStates p)
            ((closureEntries p).flatMap (bodyBlocks p)))) →
      ∀ v, s'.defs v → operandOK p s'.blk v → ∀ except,
        SilentExcept a' ((abstractStates p (s'.blk, s'.idx)).vals v)
          except →
        ¬ TokenSilent a' (.obj except) →
        ∀ o, s'.env v = .obj o →
        ValToken p h.R s'.iv (s'.env v) (.obj except) →
        StrongAObj p except →
        LoggedFineObj s' o ∨
        (∃ x, except = .site x ∧ ghost'.latest x = some o ∧
          ∀ e, (∃ b ∈ bodyBlocks p e, x ∈ instrsOf p b) →
            ghost'.instEpoch o = ghost'.allocEpoch x ∧
            ghost'.allocEpoch x ≤ ghost'.epoch e ∧
            HolderPlace p h.R s' (s'.env v)) ∨
        (∃ origin ty, except = .unknown origin ty) ∨
        a'.prov except .unknown)
    (hvalsCurrentToken :
      ((instrsOf p s'.blk)[s'.idx]? = none ∧ p.succsOf s'.blk = [] ∧
        s'.frames = [] ∧ s'.defers ≠ [] ∧
        a' = (abstractStates p (s'.blk, s'.idx)).join
          (exitsJoin p (abstractStates p)
            ((closureEntries p).flatMap (bodyBlocks p)))) →
      (∀ v, s'.defs v →
        (∃ t, ValToken p h.R s'.iv (s'.env v) t ∧
          (abstractStates p (s'.blk, s'.idx)).vals v t) ∧
        (abstractStates p (s'.blk, s'.idx)).defs v) ∧
      ∀ o, ∃ q, (abstractStates p (s'.blk, s'.idx)).prov o q)
    (horigin2 : ∀ w T', Holder2 p h.R s' a' w T' →
      (∃ T, Holder2 p h.R s h.a w T ∧ (∀ t, T t → T' t) ∧
        (∃ tok, T tok ∧ ValToken p h.R s.iv w tok)) ∨
        HolderDirect p h.R s' a' ghost' w T')
    (halphaCellsToken : ∀ inst path o path', h.R inst o →
      PathCorr s'.iv path path' →
      (∀ w, s'.cells (inst, path) = some w →
        ∃ t, ValToken p h.R s'.iv w t ∧ a'.cells ⟨o, path'⟩ t) ∧
      (s'.cells (inst, path) = none →
        a'.cells ⟨o, path'⟩ .nil ∨ a'.cells ⟨o, path'⟩ .unknown))
    (hexceptionGhost : ∀ w T' except o,
      Holder p h.R s' a' w T' → SilentExcept a' T' except →
      ¬ TokenSilent a' (.obj except) →
      w = .obj o → ValToken p h.R s'.iv w (.obj except) →
      StrongAObj p except →
      (∃ x, except = .site x ∧ h.ghost.latest x = some o ∧
        ∀ e, (∃ b ∈ bodyBlocks p e, x ∈ instrsOf p b) →
          h.ghost.instEpoch o = h.ghost.allocEpoch x ∧
          h.ghost.allocEpoch x ≤ h.ghost.epoch e ∧
          HolderPlace p h.R s w) →
      LoggedFineObj s' o ∨
      (∃ x, except = .site x ∧ ghost'.latest x = some o ∧
        ∀ e, (∃ b ∈ bodyBlocks p e, x ∈ instrsOf p b) →
          ghost'.instEpoch o = ghost'.allocEpoch x ∧
          ghost'.allocEpoch x ≤ ghost'.epoch e ∧
          HolderPlace p h.R s' w))
    (hexceptionGhost2 : ∀ w T' except o,
      Holder2 p h.R s' a' w T' → SilentExcept a' T' except →
      ¬ TokenSilent a' (.obj except) →
      w = .obj o → ValToken p h.R s'.iv w (.obj except) →
      StrongAObj p except →
      (∃ x, except = .site x ∧ h.ghost.latest x = some o ∧
        ∀ e, (∃ b ∈ bodyBlocks p e, x ∈ instrsOf p b) →
          h.ghost.instEpoch o = h.ghost.allocEpoch x ∧
          h.ghost.allocEpoch x ≤ h.ghost.epoch e ∧
          HolderPlace p h.R s w) →
      LoggedFineObj s' o ∨
      (∃ x, except = .site x ∧ ghost'.latest x = some o ∧
        ∀ e, (∃ b ∈ bodyBlocks p e, x ∈ instrsOf p b) →
          ghost'.instEpoch o = ghost'.allocEpoch x ∧
          ghost'.allocEpoch x ≤ ghost'.epoch e ∧
          HolderPlace p h.R s' w)) :
    ∃ h' : Inv p s', h'.R = h.R ∧ h'.ghost = ghost' ∧ h'.a = a' := by
  have hprov : ∀ w T, Holder p h.R s h.a w T → ∀ except,
      SilentExcept a' T except → ∀ o, T (.obj o) →
      ∃ q, h.a.prov o q := by
    intro w T hholder except hsil o ht
    exact h.provTokens w T hholder a'
      (Or.inr (Or.inl ⟨except, hsil⟩)) o ht
  have hholderFine : ∀ w T', Holder p h.R s' a' w T' → ∀ except,
      SilentExcept a' T' except → ∀ o bobj, w = .obj o →
      T' (.obj bobj) → ValToken p h.R s'.iv w (.obj bobj) →
      LoggedFineObj s' o ∨
        ((bobj = except ∨ mayAlias p bobj except = true) ∧
          ¬ TokenSilent a' (.obj except) ∧
          h.R o except) := by
    intro w T' hholder' except hsil o bobj hw htok hval
    obtain ⟨hor, -, -, -⟩ := horigin w T' hholder'
    rcases hor with ⟨T, hholder, hsub, htokexists⟩ | hdirect
    · rw [hiv] at hval
      rcases h.holderFine_of_le hle hprov hholder hsub htokexists hsil
        hw htok hval with hfine | hexc
      · exact Or.inl ((hheap o).2 hfine)
      · exact Or.inr hexc
    · exact hdirect.1 except hsil o bobj hw htok hval
  refine ⟨{ R := h.R
            ghost := ghost'
            a := a'
            alpha := ⟨halphaVals, halphaDefs, ?_, halphaAddress,
              halphaRoot, halphaCells⟩
            alphaPoint := halphaPoint
            a_le := ha_le
            aClosed := hclosed
            pointValid := hpointValid
            aliasComplete := h.aliasComplete
            unknownUnique := h.unknownUnique
            unknownOrigin := h.unknownOrigin
            siteOrigin := h.siteOrigin
            rootRel := hrootRel
            defsOperandOK := hdefsOperandOK
            defsShape := hdefsShape
            defsOrigin := hdefsOrigin
            snapShape := hsnapShape
            deferShape := hdeferShape
            frameVals := hframeVals
            framePersist := hframePersist
            frameOriginValid := hframeOriginValid
            topBody := htopBody
            stackBody := hstackBody
            execBefore := hexecBefore
            allocExec := hallocExec
            latestRel := hlatestRel
            uniqueAddrHolder := fun addrId c hstrong w T w' T'
              _ _ _ _ inst _ inst' _ hw hw' _ _ hval hval' => by
              subst hw
              subst hw'
              exact h.strongStoreUnique addrId c hstrong inst inst'
                hval.1 hval'.1
            strongStoreUnique := h.strongStoreUnique
            exceptionLatest := ?_
            chainLatest := hchainLatest
            provAll := hprovAll
            funcRegion := hfuncRegion
            frameRegion := hframeRegion
            provNonempty := ?_
            provTokens := ?_
            provPoint := hprovPoint
            holderFine := hholderFine
            holderFineCurrent := hholderFineCurrent
            exceptionLatestCurrent := hexceptionLatestCurrent
            valsCurrentToken := hvalsCurrentToken
            alphaCellsToken := halphaCellsToken
            holderFine2 := ?_
            exceptionLatest2 := ?_
            holderReach := ?_
            rootHolderDefs := hrootHolderDefs }, rfl, rfl, rfl⟩
  · intro w T' hholder' hsil o aobj hw htok hval
    rcases hholderFine w T' hholder' aobj
      (fun t ht => Or.inr (hsil t ht)) o aobj hw htok hval with
      hfine | ⟨-, hnotsil, -⟩
    · exact hfine
    · exact absurd (hsil (.obj aobj) htok) hnotsil
  · intro w T' hholder' except hsil hnotsil o hw hval hstrong
    obtain ⟨hor, -, -, -⟩ := horigin w T' hholder'
    rcases hor with ⟨T, hholder, hsub, htokexists⟩ | hdirect
    · rw [hiv] at hval
      rcases h.exceptionLatest_of_le hle hprov hholder hsub htokexists
        hsil hnotsil hw hval hstrong with
        hfine | hexc | hunk | hprov_unknown
      · exact Or.inl ((hheap o).2 hfine)
      · exact (hexceptionGhost w T' except o hholder' hsil hnotsil
          hw (by rw [hiv]; exact hval) hstrong hexc).elim
          Or.inl (fun hsite => Or.inr (Or.inl hsite))
      · exact Or.inr (Or.inr (Or.inl hunk))
      · exact Or.inr (Or.inr (Or.inr hprov_unknown))
    · exact hdirect.2 except hsil hnotsil o hw hval hstrong
  · intro w T' aobj hholder' o hw htok hval
    obtain ⟨-, -, -, hprov'⟩ := horigin w T' hholder'
    exact hprov' o aobj htok hw hval
  · intro w T' hholder' a₁ hkind o htok
    obtain ⟨-, -, hprov', -⟩ := horigin w T' hholder'
    exact hprov' a₁ hkind o htok
  · intro w T' hholder' except hsil o bobj hw htok hval
    rcases horigin2 w T' hholder' with
      ⟨T, hholder, hsub, htokexists⟩ | hdirect
    · rw [hiv] at hval
      rcases h.holderFine2_of_le hle
          (fun w T _ except _ o _ => h.provAll o)
          hholder hsub htokexists hsil hw htok hval with
        hfine | hexc
      · exact Or.inl ((hheap o).2 hfine)
      · exact Or.inr hexc
    · exact hdirect.1 except hsil o bobj hw htok hval
  · intro w T' hholder' except hsil hnotsil o hw hval hstrong
    rcases horigin2 w T' hholder' with
      ⟨T, hholder, hsub, htokexists⟩ | hdirect
    · rw [hiv] at hval
      rcases h.exceptionLatest2_of_le hle
          (fun w T _ except _ o _ => h.provAll o)
          hholder hsub htokexists hsil hnotsil hw hval hstrong with
        hfine | hexc | hunk | hprov_unknown
      · exact Or.inl ((hheap o).2 hfine)
      · exact (hexceptionGhost2 w T' except o hholder' hsil
          hnotsil hw (by rw [hiv]; exact hval) hstrong hexc).elim
          Or.inl (fun hsite => Or.inr (Or.inl hsite))
      · exact Or.inr (Or.inr (Or.inl hunk))
      · exact Or.inr (Or.inr (Or.inr hprov_unknown))
    · exact hdirect.2 except hsil hnotsil o hw hval hstrong
  · intro w T' hholder' hkind t ht
    obtain ⟨-, hreach, -, -⟩ := horigin w T' hholder'
    exact hreach a' hkind t ht



/-- A holder holds a token of its concrete value: an env holder by
the invariant's values, a cell holder by the root reading of its
cell, a frame holder by the frame's values, a deferred or snapshot
root by the root token at the body's entry. -/
theorem Inv.holder_token_exists {p : Prog} {s : CState} (h : Inv p s)
    {w : CVal} {T : AVal} (hholder : Holder p h.R s h.a w T) :
    ∃ tok, T tok ∧ ValToken p h.R s.iv w tok := by
  cases hholder with
  | env hdefs _ =>
    obtain ⟨t, ht, ha⟩ := h.alpha.1 _ hdefs
    exact ⟨t, ha, ht⟩
  | cell hR hpath hcell hload =>
    obtain ⟨r, known, hr, hdefs, henv, hRroot, hobj⟩ := hload
    obtain ⟨t, ht, ha⟩ :=
      (h.alpha.2.2.2.2.1 r known _ hr hdefs henv (hobj ▸ hRroot) _ _
        hpath).1 _ hcell
    refine ⟨t, ?_, ht⟩
    simpa [← hobj] using ha
  | frame hf hdefs _ =>
    obtain ⟨t, ht, ha⟩ := ((h.frameVals _ hf).2.2.2.1 _ hdefs).1
    exact ⟨t, ha, ht⟩
  | defer hd hdefs hr =>
    rename_i d v known
    obtain ⟨m, hm, -, hshape⟩ := h.deferShape _ hd
    obtain ⟨-, known', inst, hr', henv, hR⟩ := hshape _ hdefs
    rw [hr] at hr'
    cases hr'
    refine ⟨.addr ⟨rootObj v known, []⟩, ?_, ?_⟩
    · apply (closed_abstractStates p _).1
      show derivedVals p _ v _
      unfold derivedVals rootObj
      cases known <;> simp [hr]
    · rw [henv]
      exact ⟨hR, PathCorr.nil⟩
  | snap hdefs hm henv hdefs' hr =>
    rename_i m e v env defs known
    obtain ⟨env', defs', henv', hshape⟩ := h.snapShape _ _ hm hdefs
    rw [henv] at henv'
    cases henv'
    obtain ⟨-, -, known', inst, hr', henvv, hR⟩ := hshape _ hdefs'
    rw [hr] at hr'
    cases hr'
    refine ⟨.addr ⟨rootObj v known, []⟩, ?_, ?_⟩
    · apply (closed_abstractStates p _).1
      show derivedVals p _ v _
      unfold derivedVals rootObj
      cases known <;> simp [hr]
    · rw [henvv]
      exact ⟨hR, PathCorr.nil⟩



/-! ## Regions

An edge stays in its region and a block is in one body, by `Shape`;
so regions are an equivalence on blocks that are in one, and an
operand read in one block of a region is read in every block of
it. -/

theorem regionSame_symm {p : Prog} {b b' : Nat}
    (h : regionSame p b b') : regionSame p b' b := by
  rcases h with ⟨h1, h2⟩ | ⟨e, he, h1, h2⟩
  · exact Or.inl ⟨h2, h1⟩
  · exact Or.inr ⟨e, he, h2, h1⟩

theorem regionSame_trans {p : Prog} (hshape : Shape p)
    {b b' b'' : Nat} (h : regionSame p b b')
    (h' : regionSame p b' b'') : regionSame p b b'' := by
  have hclo : ∀ {e b}, b ∈ bodyBlocks p e → p.cloOf b = true := by
    intro e b hb
    unfold bodyBlocks at hb
    exact (List.mem_filter.1 hb).2
  rcases h with ⟨h1, h2⟩ | ⟨e, he, h1, h2⟩
  · rcases h' with ⟨-, h3⟩ | ⟨e, -, h3, -⟩
    · exact Or.inl ⟨h1, h3⟩
    · rw [hclo h3] at h2
      cases h2
  · rcases h' with ⟨h3, -⟩ | ⟨e', he', h3, h4⟩
    · rw [hclo h2] at h3
      cases h3
    · have : e = e' := hshape.2.2.2.2.2.2.2.2.2.2.1 b' e e' he he' h2 h3
      subst this
      exact Or.inr ⟨e, he, h1, h4⟩

theorem operandOK_of_regionSame {p : Prog} (hshape : Shape p)
    {b b' y : Nat} (h : regionSame p b b') (hy : operandOK p b y) :
    operandOK p b' y := by
  rcases hy with hder | ⟨b'', hb'', hy⟩
  · exact Or.inl hder
  · exact Or.inr ⟨b'', regionSame_trans hshape
      (regionSame_symm h) hb'', hy⟩

theorem regionSame_refl {p : Prog} (hshape : Shape p) {b : Nat}
    (hb : b < p.blocks.length) : regionSame p b b := by
  by_cases hclo : p.cloOf b = true
  · obtain ⟨e, he, hb⟩ := hshape.2.2.2.2.1 b hclo
    exact Or.inr ⟨e, he, hb, hb⟩
  · have : p.cloOf b = false := by
      cases h : p.cloOf b with
      | false => rfl
      | true => exact absurd h hclo
    exact Or.inl ⟨this, this⟩



/-! ## The blocks that follow

`Prog.following` is `closeIter` for one more round than there are
blocks; that is enough rounds to be closed under successors, so a
block that follows a block is followed by its successors. This is
what an executed point staying behind the run rests on. -/

theorem nodup_addNew_nil : ∀ (xs : List Nat), (addNew [] xs).Nodup := by
  intro xs
  unfold addNew
  have key : ∀ (xs acc : List Nat), acc.Nodup →
      (xs.foldl (fun acc x => if x ∈ acc then acc else acc ++ [x])
        acc).Nodup := by
    intro xs
    induction xs with
    | nil => intro acc hacc; simpa using hacc
    | cons y ys ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      by_cases hy : y ∈ acc
      · simp only [hy, ↓reduceIte]
        exact ih acc hacc
      · simp only [hy, ↓reduceIte]
        refine ih (acc ++ [y]) ?_
        rw [List.nodup_append]
        refine ⟨hacc, by simp [List.Nodup], ?_⟩
        intro z hz b hb hab
        have hb' : b = y := List.mem_singleton.1 hb
        exact hy (hab.trans hb' ▸ hz)
  exact key xs [] (List.nodup_nil)

theorem mem_addNew_nil {l : List Nat} {x : Nat} :
    x ∈ addNew [] l ↔ x ∈ l := by
  rw [mem_addNew]
  simp

theorem addNew_length_eq_of_subset {l xs : List Nat}
    (h : ∀ z ∈ xs, z ∈ l) : (addNew l xs).length = l.length := by
  unfold addNew
  have key : ∀ (xs acc : List Nat), (∀ z ∈ xs, z ∈ acc) →
      (xs.foldl (fun acc x => if x ∈ acc then acc else acc ++ [x])
        acc).length = acc.length := by
    intro xs
    induction xs with
    | nil => intro acc _; rfl
    | cons y ys ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      have hy : y ∈ acc := hacc y List.mem_cons_self
      simp only [hy, ↓reduceIte]
      exact ih acc (fun z hz => hacc z (List.mem_cons_of_mem y hz))
  exact key xs l h

theorem addNew_length_gt_of_mem_not_mem {l xs : List Nat} {z : Nat}
    (hz : z ∈ xs) (hz' : z ∉ l) : l.length < (addNew l xs).length := by
  unfold addNew
  have key : ∀ (xs acc : List Nat), z ∈ xs → z ∉ acc →
      acc.length < (xs.foldl
        (fun acc x => if x ∈ acc then acc else acc ++ [x]) acc).length := by
    intro xs
    induction xs with
    | nil => intro acc hz; cases hz
    | cons y ys ih =>
      intro acc hz hz'
      simp only [List.foldl_cons]
      by_cases hy : y ∈ acc
      · simp only [hy, ↓reduceIte]
        refine ih acc ?_ hz'
        cases hz with
        | head => exact absurd hy hz'
        | tail _ hz => exact hz
      · simp only [hy, ↓reduceIte]
        have hlen : acc.length < (acc ++ [y]).length := by simp
        by_cases hz'' : z ∈ acc ++ [y]
        · -- z is y, and the rest only grows
          have hge : (acc ++ [y]).length ≤
              (ys.foldl (fun acc x => if x ∈ acc then acc else acc ++ [x])
                (acc ++ [y])).length := by
            have key2 : ∀ (xs acc : List Nat), acc.length ≤
                (xs.foldl (fun acc x => if x ∈ acc then acc else acc ++ [x])
                  acc).length := by
              intro xs
              induction xs with
              | nil => intro acc; exact Nat.le_refl _
              | cons y ys ih =>
                intro acc
                simp only [List.foldl_cons]
                by_cases hy : y ∈ acc
                · simp only [hy, ↓reduceIte]
                  exact ih acc
                · simp only [hy, ↓reduceIte]
                  refine Nat.le_trans (by simp : acc.length ≤
                    (acc ++ [y]).length) (ih (acc ++ [y]))
            exact key2 ys (acc ++ [y])
          omega
        · have := ih (acc ++ [y]) (by
            cases hz with
            | head =>
              exfalso
              exact hz'' (by simp)
            | tail _ hz => exact hz) hz''
          omega
  exact key xs l hz hz'

theorem dedup_length_le_of_values_lt {nb : Nat} {l : List Nat}
    (h : ∀ x ∈ l, x < nb) : (addNew [] l).length ≤ nb := by
  have hsub : addNew [] l ⊆ List.range nb := by
    intro x hx
    exact List.mem_range.2 (h x (mem_addNew_nil.1 hx))
  have := List.Nodup.length_le_of_subset (nodup_addNew_nil l) hsub
  simpa using this

theorem dedup_length_lt_of_mem_not_mem {l l' : List Nat} {z : Nat}
    (hsub : ∀ x ∈ l, x ∈ l') (hz : z ∈ l') (hz' : z ∉ l) :
    (addNew [] l).length < (addNew [] l').length := by
  by_cases hlen : (addNew [] l').length ≤ (addNew [] l).length
  · exfalso
    have hz'' : z ∉ addNew [] l := fun h => hz' (mem_addNew_nil.1 h)
    have hnodup : (z :: addNew [] l).Nodup :=
      List.nodup_cons.2 ⟨hz'', nodup_addNew_nil l⟩
    have hsub' : z :: addNew [] l ⊆ addNew [] l' := by
      intro w hw
      cases hw with
      | head => exact mem_addNew_nil.2 hz
      | tail _ hw =>
        exact mem_addNew_nil.2 (hsub w (mem_addNew_nil.1 hw))
    have := List.Nodup.length_le_of_subset hnodup hsub'
    simp only [List.length_cons] at this
    omega
  · omega

theorem closeIter_closed {next : Nat → List Nat} {nb : Nat}
    (hnext : ∀ x y, y ∈ next x → y < nb) :
    ∀ (f : Nat) (l : List Nat), (∀ x ∈ l, x < nb) →
      nb ≤ (addNew [] l).length + f →
      ∀ x ∈ closeIter next f l, ∀ y ∈ next x,
        y ∈ closeIter next f l := by
  intro f
  induction f with
  | zero =>
    intro l hl hlen x hx y hy
    simp only [closeIter] at hx ⊢
    have hy' : y < nb := hnext x y hy
    have hlen' : (addNew [] l).length = nb := by
      have := dedup_length_le_of_values_lt hl
      omega
    by_cases hy'' : y ∈ l
    · exact hy''
    · exfalso
      have hlt := dedup_length_lt_of_mem_not_mem
        (l := l) (l' := y :: l) (z := y)
        (fun w hw => List.mem_cons_of_mem y hw)
        (List.mem_cons_self) hy''
      have hle := dedup_length_le_of_values_lt
        (l := y :: l) (by
          intro w hw
          cases hw with
          | head => exact hy'
          | tail _ hw => exact hl w hw)
      omega
  | succ f ih =>
    intro l hl hlen x hx y hy
    simp only [closeIter] at hx ⊢
    by_cases hsat : (addNew l (l.flatMap next)).length = l.length
    · rw [if_pos hsat] at hx ⊢
      have hsub : ∀ z ∈ l.flatMap next, z ∈ l := by
        intro z hz
        by_cases hz' : z ∈ l
        · exact hz'
        · exfalso
          have hlt := addNew_length_gt_of_mem_not_mem hz hz'
          omega
      exact hsub y (List.mem_flatMap.2 ⟨x, hx, hy⟩)
    · rw [if_neg hsat] at hx ⊢
      refine ih (addNew l (l.flatMap next)) ?_ ?_ x hx y hy
      · intro z hz
        rcases mem_addNew.1 hz with hz | hz
        · exact hl z hz
        · obtain ⟨u, -, hu⟩ := List.mem_flatMap.1 hz
          exact hnext u z hu
      · -- a new block was added, so the dedup length grew
        have hex : ∃ z ∈ l.flatMap next, z ∉ l := by
          by_cases hall : ∀ z ∈ l.flatMap next, z ∈ l
          · exfalso
            exact hsat (addNew_length_eq_of_subset hall)
          · by_cases hex : ∃ z ∈ l.flatMap next, z ∉ l
            · exact hex
            · exfalso
              exact hall (fun z hz => by
                by_cases hz' : z ∈ l
                · exact hz'
                · exact absurd ⟨z, hz, hz'⟩ hex)
        obtain ⟨z, hz, hz'⟩ := hex
        have hlt := dedup_length_lt_of_mem_not_mem
          (l := l) (l' := addNew l (l.flatMap next)) (z := z)
          (fun u hu => mem_addNew.2 (Or.inl hu))
          (mem_addNew.2 (Or.inr hz)) hz'
        omega

theorem following_succ_mem {p : Prog} (hwf : p.wf = true)
    {b c t : Nat} (hc : c ∈ p.following b)
    (ht : t ∈ p.succsOf c) : t ∈ p.following b := by
  unfold Prog.following at hc ⊢
  have hsucc_lt : ∀ x y, y ∈ p.succsOf x → y < p.blocks.length := by
    intro x y hy
    unfold Prog.succsOf at hy
    cases hb : p.blocks[x]? with
    | none =>
      simp only [hb, Option.map_none, Option.getD_none] at hy
      cases hy
    | some blk =>
      simp only [hb, Option.map_some, Option.getD_some] at hy
      obtain ⟨bt, hbt, -⟩ := Prog.wf_succ hwf hb hy
      exact (List.getElem?_eq_some_iff.1 hbt).1
  refine closeIter_closed (nb := p.blocks.length) hsucc_lt
    (p.blocks.length + 1) _ (fun x hx => hsucc_lt b x (by
      unfold Prog.succsOf
      exact hx)) ?_ c hc t ht
  have := dedup_length_le_of_values_lt
    (l := ((p.blocks[b]?).map (·.succs)).getD [])
    (fun x hx => hsucc_lt b x (by
      unfold Prog.succsOf
      exact hx))
  omega



/-! ## Where a transfer's token comes from -/

theorem transfer_vals_token_origin {p : Prog} {s : AState}
    {x y : Nat} {t : Token} (h : (transfer p s x).vals y t) :
    (∃ v, s.vals v t) ∨ (∃ c, s.cells c t) ∨ t = .unknown ∨
    t = .nil ∨ t = .obj (.site x) ∨ t = .addr ⟨.site x, []⟩ := by
  by_cases hyx : y = x
  · subst hyx
    unfold transfer at h
    cases hop : p.ops[y]? with
    | none =>
      simp only [hop, AState.setVal, AState.setCtx, ↓reduceIte] at h
      exact Or.inl ⟨y, h⟩
    | some op =>
      cases op with
      | unknown =>
        simp only [hop, AState.setVal, AState.setCtx, ↓reduceIte] at h
        exact Or.inr (Or.inr (Or.inl h))
      | nilConst =>
        simp only [hop, AState.setVal, AState.setCtx, ↓reduceIte] at h
        exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      | call ei recv fresh =>
        simp only [hop, AState.setVal, AState.setCtx, ↓reduceIte] at h
        cases hcat : catalog[ei]? with
        | none =>
          simp only [hcat, AState.setVal, AState.setCtx, ↓reduceIte] at h
          exact Or.inr (Or.inr (Or.inl h))
        | some e =>
          simp only [hcat, AState.setVal, AState.setCtx, ↓reduceIte] at h
          unfold callTransfer at h
          cases recv with
          | none =>
            cases hrecv : e.recv with
            | none =>
              by_cases hmakes : makesObject e = true
              · simp only [hrecv, hmakes, ↓reduceIte, AState.setVal, AState.setCtx, ↓reduceIte] at h
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
              · have hmakes' : makesObject e = false := by
                  cases hmk : makesObject e with
                  | false => rfl
                  | true => exact absurd hmk hmakes
                simp only [hrecv, hmakes', Bool.false_eq_true, ↓reduceIte, AState.setVal, AState.setCtx, ↓reduceIte] at h
                by_cases hresult : e.result = .none
                · simp only [hresult, ↓reduceIte, AState.setVal, AState.setCtx, ↓reduceIte] at h
                · simp only [hresult, ↓reduceIte, AState.setVal, AState.setCtx, ↓reduceIte] at h
                  exact Or.inr (Or.inr (Or.inl h))
            | event =>
              simp only [hrecv, AState.setVal, AState.setCtx, ↓reduceIte] at h
              exact Or.inr (Or.inr (Or.inl h))
            | logger =>
              simp only [hrecv, AState.setVal, AState.setCtx, ↓reduceIte] at h
              exact Or.inr (Or.inr (Or.inl h))
            | context =>
              simp only [hrecv, AState.setVal, AState.setCtx, ↓reduceIte] at h
              exact Or.inr (Or.inr (Or.inl h))
          | some r =>
            cases heffect : e.effect with
            | writes =>
              simp only [heffect, AState.setVal, AState.setCtx, ↓reduceIte] at h
            | logsDirectly =>
              simp only [heffect, AState.setVal, AState.setCtx, ↓reduceIte] at h
            | returnsSelf =>
              simp only [heffect, AState.setVal, AState.setCtx, ↓reduceIte] at h
              exact Or.inl ⟨r, h⟩
            | setsSlot b =>
              cases b with
              | true =>
                simp only [heffect, AState.setVal, AState.setCtx, ↓reduceIte] at h
                exact Or.inl ⟨r, h⟩
              | false =>
                simp only [heffect, AState.setVal, AState.setCtx, ↓reduceIte] at h
                rcases h with ⟨-, rfl⟩ | ⟨⟨-, -, rfl⟩⟩ | ⟨-, rfl⟩
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
                · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                · exact Or.inr (Or.inr (Or.inl rfl))
            | returnsNil =>
              simp only [heffect, AState.setVal, AState.setCtx, ↓reduceIte] at h
              exact Or.inr (Or.inr (Or.inr (Or.inl h.2)))
            | updatesInPlace =>
              simp only [heffect, AState.setVal, AState.setCtx, ↓reduceIte] at h
            | unrelated =>
              simp only [heffect, AState.setVal, AState.setCtx, ↓reduceIte] at h
              by_cases hresult : e.result = .none
              · simp only [hresult, ↓reduceIte, AState.setVal, AState.setCtx, ↓reduceIte] at h
              · simp only [hresult, ↓reduceIte, AState.setVal, AState.setCtx, ↓reduceIte] at h
                exact Or.inr (Or.inr (Or.inl h.2))
            | copiesSlot =>
              simp only [heffect, AState.setVal, AState.setCtx, ↓reduceIte] at h
              rcases h with ⟨-, rfl⟩ | ⟨⟨-, -, rfl⟩⟩ | ⟨-, rfl⟩
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
              · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
              · exact Or.inr (Or.inr (Or.inl rfl))
            | dropsSlot =>
              simp only [heffect, AState.setVal, AState.setCtx, ↓reduceIte] at h
              rcases h with ⟨-, rfl⟩ | ⟨⟨-, -, rfl⟩⟩ | ⟨-, rfl⟩
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
              · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
              · exact Or.inr (Or.inr (Or.inl rfl))
            | emptySlot =>
              simp only [heffect, AState.setVal, AState.setCtx, ↓reduceIte] at h
              rcases h with ⟨-, rfl⟩ | ⟨⟨-, -, rfl⟩⟩ | ⟨-, rfl⟩
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
              · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
              · exact Or.inr (Or.inr (Or.inl rfl))
            | fromGlobal =>
              simp only [heffect, AState.setVal, AState.setCtx, ↓reduceIte] at h
              rcases h with ⟨-, rfl⟩ | ⟨⟨-, -, rfl⟩⟩ | ⟨-, rfl⟩
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
              · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
              · exact Or.inr (Or.inr (Or.inl rfl))
            | returnsStored =>
              simp only [heffect, AState.setVal, AState.setCtx, ↓reduceIte] at h
              rcases h with ⟨-, rfl⟩ | ⟨⟨-, -, rfl⟩⟩ | ⟨-, rfl⟩
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
              · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
              · exact Or.inr (Or.inr (Or.inl rfl))
      | litCall param arg =>
        simp only [hop, AState.setVal, AState.setCtx, ↓reduceIte] at h
        by_cases hparam : y = param
        · simp only [hparam, ↓reduceIte, AState.setVal, AState.setCtx, ↓reduceIte] at h
          exact Or.inl ⟨arg, h⟩
        · simp only [hparam, ↓reduceIte, AState.setVal, AState.setCtx, ↓reduceIte] at h
          exact Or.inl ⟨arg, h⟩
      | root known =>
        cases known with
        | true =>
          simp only [hop, AState.setVal, AState.setCtx, ↓reduceIte] at h
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
        | false =>
          simp only [hop, AState.setVal, AState.setCtx, ↓reduceIte] at h
          exact Or.inl ⟨y, h⟩
      | store a v =>
        simp only [hop, storeTokens_vals, AState.setVal, AState.setCtx, ↓reduceIte] at h
        exact Or.inl ⟨y, h⟩
      | load a =>
        simp only [hop, AState.setVal, AState.setCtx, ↓reduceIte] at h
        rcases loadTokens_cases h with ⟨c, -, hc⟩ | ⟨-, rfl⟩
        · exact Or.inr (Or.inl ⟨c, hc⟩)
        · exact Or.inr (Or.inr (Or.inl rfl))
      | mkClosure e =>
        simp only [hop, AState.setVal, AState.setCtx, ↓reduceIte] at h
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      | phi edges =>
        simp only [hop, AState.setVal, AState.setCtx, ↓reduceIte] at h
        exact Or.inl ⟨y, h⟩
      | litParam args =>
        simp only [hop, AState.setVal, AState.setCtx, ↓reduceIte] at h
        exact Or.inl ⟨y, h⟩
      | fieldAddr b k =>
        simp only [hop, AState.setVal, AState.setCtx, ↓reduceIte] at h
        exact Or.inl ⟨y, h⟩
      | indexAddr b ix =>
        simp only [hop, AState.setVal, AState.setCtx, ↓reduceIte] at h
        exact Or.inl ⟨y, h⟩
      | callFn e =>
        simp only [hop, AState.setVal, AState.setCtx, ↓reduceIte] at h
        exact Or.inl ⟨y, h⟩
      | deferFn e =>
        simp only [hop, AState.setVal, AState.setCtx, ↓reduceIte] at h
        exact Or.inl ⟨y, h⟩
  · by_cases hparam : ∃ param arg,
        p.ops[x]? = some (.litCall param arg) ∧ y = param
    · obtain ⟨param, arg, hop, rfl⟩ := hparam
      unfold transfer at h
      simp only [hop, ↓reduceIte, AState.setVal, AState.setCtx, ↓reduceIte] at h
      exact Or.inl ⟨arg, h⟩
    · have hne := transfer_vals_ne (p := p) (s := s) (x := x) (y := y)
        hyx (fun param arg hop hyparam =>
          hparam ⟨param, arg, hop, hyparam⟩)
      rw [hne] at h
      exact Or.inl ⟨y, h⟩

theorem transfer_cells_token_origin {p : Prog} {s : AState}
    {x : Nat} {c : ACell} {t : Token}
    (h : (transfer p s x).cells c t) :
    s.cells c t ∨ (∃ v, s.vals v t) ∨ t = .unknown ∨ t = .nil := by
  unfold transfer at h
  cases hop : p.ops[x]? with
  | none =>
    simp only [hop] at h
    exact Or.inl h
  | some op =>
    cases op with
    | unknown =>
      simp only [hop, AState.setVal_cells, AState.setCtx] at h
      rcases havoc_cells_cases h with h | ⟨-, rfl⟩
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl rfl))
    | nilConst =>
      simp only [hop, AState.setVal_cells] at h
      exact Or.inl h
    | call ei recv fresh =>
      simp only [hop] at h
      cases hcat : catalog[ei]? with
      | none =>
        simp only [hcat, AState.setVal_cells] at h
        rcases havoc_cells_cases h with h | ⟨-, rfl⟩
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl rfl))
      | some e =>
        simp only [hcat] at h
        unfold callTransfer at h
        cases recv with
        | none =>
          cases hrecv : e.recv with
          | none =>
            by_cases hmakes : makesObject e = true
            · simp only [hrecv, hmakes, ↓reduceIte,
                AState.setVal_cells, AState.joinProv_cells] at h
              rcases h with h | ⟨-, rfl⟩
              · exact Or.inl h
              · exact Or.inr (Or.inr (Or.inr rfl))
            · have hmakes' : makesObject e = false := by
                cases hmk : makesObject e with
                | false => rfl
                | true => exact absurd hmk hmakes
              by_cases hresult : e.result = .none <;>
                simp only [hrecv, hmakes', Bool.false_eq_true, ↓reduceIte,
                  hresult, AState.setVal_cells] at h <;>
                exact Or.inl h
          | event =>
            simp only [hrecv, AState.setVal_cells] at h
            rcases havoc_cells_cases h with h | ⟨-, rfl⟩
            · exact Or.inl h
            · exact Or.inr (Or.inr (Or.inl rfl))
          | logger =>
            simp only [hrecv, AState.setVal_cells] at h
            rcases havoc_cells_cases h with h | ⟨-, rfl⟩
            · exact Or.inl h
            · exact Or.inr (Or.inr (Or.inl rfl))
          | context =>
            simp only [hrecv, AState.setVal_cells] at h
            rcases havoc_cells_cases h with h | ⟨-, rfl⟩
            · exact Or.inl h
            · exact Or.inr (Or.inr (Or.inl rfl))
        | some r =>
          cases heffect : e.effect with
          | writes =>
            simp only [heffect, AState.setVal_cells] at h
            exact Or.inl h
          | logsDirectly =>
            simp only [heffect, AState.setVal_cells] at h
            exact Or.inl h
          | returnsSelf =>
            simp only [heffect, AState.setVal_cells] at h
            exact Or.inl h
          | setsSlot b =>
            cases b with
            | true =>
              simp only [heffect, AState.setVal_cells] at h
              exact Or.inl h
            | false =>
              simp only [heffect, AState.setVal_cells,
                AState.joinProv_cells] at h
              rcases h with h | ⟨-, rfl⟩
              · exact Or.inl h
              · exact Or.inr (Or.inr (Or.inr rfl))
          | returnsNil =>
            simp only [heffect, AState.setVal_cells] at h
            exact Or.inl h
          | updatesInPlace =>
            simp only [heffect, AState.setVal_cells] at h
            exact Or.inl h
          | unrelated =>
            simp only [heffect] at h
            by_cases hresult : e.result = .none
            · simp only [hresult, ↓reduceIte, AState.setVal_cells] at h
              exact Or.inl h
            · simp only [hresult, ↓reduceIte, AState.setVal_cells] at h
              exact Or.inl h
          | copiesSlot =>
            simp only [heffect, AState.setVal_cells,
              AState.joinProv_cells] at h
            rcases h with h | ⟨-, rfl⟩
            · exact Or.inl h
            · exact Or.inr (Or.inr (Or.inr rfl))
          | dropsSlot =>
            simp only [heffect, AState.setVal_cells,
              AState.joinProv_cells] at h
            rcases h with h | ⟨-, rfl⟩
            · exact Or.inl h
            · exact Or.inr (Or.inr (Or.inr rfl))
          | emptySlot =>
            simp only [heffect, AState.setVal_cells,
              AState.joinProv_cells] at h
            rcases h with h | ⟨-, rfl⟩
            · exact Or.inl h
            · exact Or.inr (Or.inr (Or.inr rfl))
          | fromGlobal =>
            simp only [heffect, AState.setVal_cells,
              AState.joinProv_cells] at h
            rcases h with h | ⟨-, rfl⟩
            · exact Or.inl h
            · exact Or.inr (Or.inr (Or.inr rfl))
          | returnsStored =>
            simp only [heffect, AState.setVal_cells,
              AState.joinProv_cells] at h
            rcases h with h | ⟨-, rfl⟩
            · exact Or.inl h
            · exact Or.inr (Or.inr (Or.inr rfl))
    | litCall param arg =>
      simp only [hop] at h
      exact Or.inl h
    | root known =>
      cases known with
      | true =>
        simp only [hop, AState.setVal_cells] at h
        rcases h with h | ⟨-, rfl⟩
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr rfl))
      | false =>
        simp only [hop] at h
        exact Or.inl h
    | store a v =>
      simp only [hop] at h
      rcases storeTokens_cells_cases h with h | hv
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨v, hv⟩)
    | load a =>
      simp only [hop, AState.setVal_cells, AState.setCtx] at h
      exact Or.inl h
    | mkClosure e =>
      simp only [hop, AState.setVal_cells] at h
      exact Or.inl h
    | phi edges =>
      simp only [hop] at h
      exact Or.inl h
    | litParam args =>
      simp only [hop] at h
      exact Or.inl h
    | fieldAddr b k =>
      simp only [hop] at h
      exact Or.inl h
    | indexAddr b ix =>
      simp only [hop] at h
      exact Or.inl h
    | callFn e =>
      simp only [hop] at h
      exact Or.inl h
    | deferFn e =>
      simp only [hop] at h
      exact Or.inl h


theorem exitsJoin_defs_mem {p : Prog} {X : Point → AState}
    {bs : List Nat} {y : Nat}
    (h : (exitsJoin p X bs).defs y) :
    ∃ b ∈ bs, (X (exitPoint p b)).defs y := by
  unfold exitsJoin at h
  obtain ⟨s, hs, h'⟩ := joinList_defs_mem h
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hs
  exact ⟨b, hb, h'⟩

theorem closureEntryState_defs_mem {p : Prog} {X : Point → AState}
    {e y : Nat} (h : (closureEntryState p X e).defs y) :
    ∃ pt, (X pt).defs y := by
  unfold closureEntryState at h
  simp only [AState.join] at h
  rcases h with (h | h) | h
  · obtain ⟨s, hs, h'⟩ := joinList_defs_mem h
    obtain ⟨pt, -, rfl⟩ := List.mem_map.mp hs
    exact ⟨pt, h'⟩
  · by_cases hne : (pointsOf p fun op => op == .deferFn e).isEmpty
    · simp only [hne, if_true, AState.bot] at h
    · simp only [hne, Bool.false_eq_true, if_false, AState.join] at h
      rcases h with h | h
      · obtain ⟨b, -, hb⟩ := exitsJoin_defs_mem h
        exact ⟨exitPoint p b, hb⟩
      · obtain ⟨b, -, hb⟩ := exitsJoin_defs_mem h
        exact ⟨exitPoint p b, hb⟩
  · by_cases hesc : p.escaping e
    · simp only [hesc, if_true] at h
      obtain ⟨s, hs, h'⟩ := joinList_defs_mem h
      obtain ⟨pt, -, rfl⟩ := List.mem_map.mp hs
      exact ⟨pt, h'⟩
    · simp only [hesc, Bool.false_eq_true, if_false, AState.bot] at h

theorem escapingWrites_defs_mem {p : Prog} {X : Point → AState}
    {y : Nat} (h : (escapingWrites p X).defs y) :
    ∃ pt, (X pt).defs y := by
  unfold escapingWrites at h
  obtain ⟨b, -, hb⟩ := exitsJoin_defs_mem h
  exact ⟨exitPoint p b, hb⟩


theorem flow_defs_cases {p : Prog} {X : Point → AState} {pt : Point}
    {y : Nat} (h : (flow p X pt).defs y) :
    derivedDefs p (X pt) y ∨
    (∃ b i x, pt = (b, i + 1) ∧ (instrsOf p b)[i]? = some x ∧
      (transfer p (X (b, i)) x).defs y) ∨
    (∃ b, pt = (b, 0) ∧
      ((∃ q, (enterBlock p q b (X (exitPoint p q))).defs y) ∨
        (closureEntryState p X b).defs y)) ∨
    ∃ pt', (X pt').defs y := by
  obtain ⟨b, i⟩ := pt
  unfold flow at h
  simp only [AState.join, derivedState] at h
  rcases h with (((h | h) | h) | h) | h
  · exact Or.inl h
  · by_cases hpt : (b, i) = (0, 0)
    · simp only [hpt, if_true] at h
      cases h
    · simp only [hpt, if_false] at h
      cases h
  · cases i with
    | zero => cases h
    | succ i =>
      cases hx : (instrsOf p b)[i]? with
      | none =>
        simp only [hx] at h
        cases h
      | some x =>
        simp only [hx] at h
        cases hop : p.ops[x]? with
        | some op =>
          cases op with
          | callFn e =>
            simp only [hop, AState.join] at h
            rcases h with h | h
            · exact Or.inr (Or.inl ⟨b, i, x, rfl, hx, h⟩)
            · obtain ⟨b', -, hb'⟩ := exitsJoin_defs_mem h
              exact Or.inr (Or.inr (Or.inr ⟨exitPoint p b', hb'⟩))
          | _ =>
            simp only [hop] at h
            exact Or.inr (Or.inl ⟨b, i, x, rfl, hx, h⟩)
        | none =>
          simp only [hop] at h
          exact Or.inr (Or.inl ⟨b, i, x, rfl, hx, h⟩)
  · cases i with
    | zero =>
      by_cases hclo : (closureEntries p).contains b
      · simp only [hclo, if_true, AState.join] at h
        rcases h with h | h
        · obtain ⟨s, hs, hst⟩ := joinList_defs_mem h
          obtain ⟨q, -, rfl⟩ := List.mem_map.mp hs
          exact Or.inr (Or.inr (Or.inl ⟨b, rfl, Or.inl ⟨q, hst⟩⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨b, rfl, Or.inr h⟩))
      · simp only [hclo, Bool.false_eq_true, if_false] at h
        obtain ⟨s, hs, hst⟩ := joinList_defs_mem h
        obtain ⟨q, -, rfl⟩ := List.mem_map.mp hs
        exact Or.inr (Or.inr (Or.inl ⟨b, rfl, Or.inl ⟨q, hst⟩⟩))
    | succ i => cases h
  · exact Or.inr (Or.inr (Or.inr (escapingWrites_defs_mem h)))

/-! ## Preservation helpers

The components a step is read in, and what they keep: executed
points stay behind the run, definedness and a nonempty provenance
carry along each component, and a holder's tokens are reachable
where the holder is read. -/

theorem mem_closeIter_of_mem {next : Nat → List Nat} :
    ∀ (f : Nat) (l : List Nat) {x : Nat}, x ∈ l →
      x ∈ closeIter next f l := by
  intro f
  induction f with
  | zero => intro l x hx; exact hx
  | succ f ih =>
    intro l x hx
    unfold closeIter
    by_cases hlen : (addNew l (l.flatMap next)).length = l.length
    · simp only [hlen, if_true]
      exact hx
    · simp only [hlen, if_false]
      exact ih _ (mem_addNew.2 (Or.inl hx))

theorem succ_mem_following {p : Prog} {b t : Nat}
    (ht : t ∈ p.succsOf b) : t ∈ p.following b :=
  mem_closeIter_of_mem _ _ ht

theorem afterPt_succ_idx {p : Prog} {pt : Point} {b i : Nat}
    (h : p.afterPt pt b i = true) : p.afterPt pt b (i + 1) = true := by
  unfold Prog.afterPt at h ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h ⊢
  rcases h with ⟨h1, h2⟩ | h
  · exact Or.inl ⟨h1, by omega⟩
  · exact Or.inr h

theorem afterPt_current_succ {p : Prog} {b i : Nat} :
    p.afterPt (b, i) b (i + 1) = true := by
  unfold Prog.afterPt
  simp

theorem afterPt_enter {p : Prog} (hwf : p.wf = true) {pt : Point}
    {q b : Nat} (hb : b ∈ p.succsOf q)
    (h : p.afterPt pt q (instrsOf p q).length = true) :
    p.afterPt pt b 0 = true := by
  unfold Prog.afterPt at h ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq, List.contains_iff_mem] at h ⊢
  rcases h with ⟨rfl, -⟩ | h
  · exact Or.inr (succ_mem_following hb)
  · exact Or.inr (following_succ_mem hwf h hb)

theorem Before.seq {p : Prog} {pt : Point} {s s' : CState}
    (hblk : s'.blk = s.blk) (hidx : s'.idx = s.idx + 1)
    (hframes : s'.frames = s.frames) (h : Before p pt s) :
    Before p pt s' := by
  rcases h with h | h | h
  · exact Or.inl (hblk ▸ hidx ▸ afterPt_succ_idx h)
  · exact Or.inr (Or.inl (hframes ▸ h))
  · exact Or.inr (Or.inr h)

theorem Before.current_seq {p : Prog} {s s' : CState}
    (hblk : s'.blk = s.blk) (hidx : s'.idx = s.idx + 1) :
    Before p (s.blk, s.idx) s' :=
  Or.inl (hblk ▸ hidx ▸ afterPt_current_succ)

theorem Before.enter {p : Prog} (hwf : p.wf = true) {pt : Point}
    {s s' : CState} {b : Nat} (hb : b ∈ p.succsOf s.blk)
    (hidx : s.idx = (instrsOf p s.blk).length)
    (hblk : s'.blk = b) (hidx' : s'.idx = 0)
    (hframes : s'.frames = s.frames) (h : Before p pt s) :
    Before p pt s' := by
  rcases h with h | h | h
  · exact Or.inl (hblk ▸ hidx' ▸
      afterPt_enter hwf hb (hidx ▸ h))
  · exact Or.inr (Or.inl (hframes ▸ h))
  · exact Or.inr (Or.inr h)

theorem Before.frame_push {p : Prog} {pt : Point} {s s' : CState}
    {f : CFrame} (hframes : s'.frames = f :: s.frames)
    (hf : p.afterPt pt s.blk s.idx = true →
      p.afterPt pt f.blk f.idx = true)
    (h : Before p pt s) : Before p pt s' := by
  rcases h with h | ⟨g, hg, hafter⟩ | h
  · exact Or.inr (Or.inl ⟨f, by rw [hframes]; exact List.mem_cons_self,
      hf h⟩)
  · exact Or.inr (Or.inl ⟨g, by
      rw [hframes]; exact List.mem_cons_of_mem f hg, hafter⟩)
  · exact Or.inr (Or.inr h)

theorem Before.ret {p : Prog} {pt : Point} {s s' : CState}
    {f : CFrame} {rest : List CFrame}
    (hframes : s.frames = f :: rest)
    (hblk : s'.blk = f.blk) (hidx : s'.idx = f.idx)
    (hframes' : s'.frames = rest)
    (hbody : p.afterPt pt s.blk s.idx = true →
      ∃ e ∈ closureEntries p, pt.1 ∈ bodyBlocks p e)
    (h : Before p pt s) : Before p pt s' := by
  rcases h with h | ⟨g, hg, hafter⟩ | h
  · exact Or.inr (Or.inr (hbody h))
  · rw [hframes] at hg
    rcases List.mem_cons.1 hg with rfl | hg
    · exact Or.inl (hblk ▸ hidx ▸ hafter)
    · exact Or.inr (Or.inl ⟨g, hframes' ▸ hg, hafter⟩)
  · exact Or.inr (Or.inr h)

/-- Definedness carries to the next point of a block. -/
theorem defs_sequential {p : Prog} {b i x y : Nat}
    (hx : (instrsOf p b)[i]? = some x)
    (h : (abstractStates p (b, i)).defs y) :
    (abstractStates p (b, i + 1)).defs y :=
  sequential_defs_le_abstractStates hx (transfer_defs_of h)

/-- Definedness of a non-Phi carries into a block from a
predecessor's exit. -/
theorem defs_enter {p : Prog} {q b y : Nat} {blk : Block}
    (hb : p.blocks[b]? = some blk) (hq : q ∈ blk.preds)
    (hy : y ∉ blk.phis)
    (h : (abstractStates p (exitPoint p q)).defs y) :
    (abstractStates p (b, 0)).defs y := by
  apply enterBlock_le_abstractStates_of_pred (p := p) (q := q) (b := b)
    (by simp [hb, hq]) |>.2.2.2.2
  unfold enterBlock
  rw [hb]
  simp only [hy, if_false]
  exact h

/-- A nonempty provenance carries to the next point, where the
receiver of a call holds a token there. -/
theorem prov_nonempty_sequential {p : Prog} {b i x : Nat}
    (hx : (instrsOf p b)[i]? = some x)
    (htok : ∀ ei r fresh, p.ops[x]? = some (.call ei (some r) fresh) →
      ∃ t, (abstractStates p (b, i)).vals r t)
    {o : AObj} (h : ∃ q, (abstractStates p (b, i)).prov o q) :
    ∃ q, (abstractStates p (b, i + 1)).prov o q := by
  obtain ⟨q, hq⟩ := transfer_prov_nonempty h
  exact ⟨q, (sequential_le_abstractStates hx htok).2.2.1 o q hq⟩

/-- A nonempty provenance carries into a block from a
predecessor's exit. -/
theorem prov_nonempty_enter {p : Prog} {q b : Nat} {blk : Block}
    (hb : p.blocks[b]? = some blk) (hq : q ∈ blk.preds)
    {o : AObj}
    (h : ∃ q', (abstractStates p (exitPoint p q)).prov o q') :
    ∃ q', (abstractStates p (b, 0)).prov o q' := by
  obtain ⟨q', hq'⟩ := h
  refine ⟨q', enterBlock_le_abstractStates_of_pred (p := p) (q := q)
    (b := b) (by simp [hb, hq]) |>.2.2.1 o q' ?_⟩
  unfold enterBlock
  rw [hb]
  exact hq'

/-- The address token of a root is in every closed state, and a
defined root's address is reachable there. -/
theorem root_addr_reach {p : Prog} {a : AState} (ha : Closed p a)
    {r : Nat} {known : Bool} (hr : p.ops[r]? = some (.root known))
    (hdefs : a.defs r) :
    ReachTok p a (.addr ⟨rootObj r known, []⟩) := by
  refine ReachTok.val hdefs (ha.1 r _ ?_)
  show derivedVals p a r _
  unfold derivedVals rootObj
  cases known <;> simp [hr]

/-- A cell of a root is covered by the root's own address. -/
theorem cellCover_root_self {p : Prog} {o : AObj} {path : List Sel} :
    cellCover p ⟨o, []⟩ ⟨o, path⟩ ≠ .none := by
  unfold cellCover
  simp only [if_true]
  unfold Place.cover Place.coverWith
  simp

/-- A zerolog call transfer's cells are monotone in the state,
apart from the havoc form where a receiver is expected but none
is given: the cells it keeps, and the nil an object-making call
joins into its site's cells, both grow with the state. -/
theorem callTransfer_cells_mono_of_not_havoc {p : Prog}
    {s s' : AState} {x : Nat} {e : Entry} {recv : Option Nat}
    {ctx : CtxVal} {c : ACell} {t : Token}
    (hcond : recv ≠ none ∨ e.recv = .none)
    (h : ∀ c' u, s.cells c' u → s'.cells c' u)
    (ht : (callTransfer p s x e recv ctx).cells c t) :
    (callTransfer p s' x e recv ctx).cells c t := by
  by_cases hr : recv = none
  · subst hr
    cases he : e.recv
    · unfold callTransfer at ht ⊢
      by_cases hmk : makesObject e = true
      · simp only [he, hmk, if_true, AState.setVal,
          AState.joinProv] at ht ⊢
        rcases ht with ht | ht
        · exact Or.inl (h c t ht)
        · exact Or.inr ht
      · by_cases hres : e.result = .none <;>
          simp only [he, hmk, Bool.false_eq_true, if_false, hres,
            if_true, AState.setVal] at ht ⊢
        · exact h c t ht
        · exact h c t ht
    all_goals
      rcases hcond with hcond | hcond
      · exact absurd rfl hcond
      · rw [he] at hcond
        cases hcond
  · cases recv with
    | none => exact absurd rfl hr
    | some r =>
      unfold callTransfer at ht ⊢
      cases heff : e.effect with
      | setsSlot b =>
        cases b
        · simp only [heff, AState.setVal, AState.joinProv] at ht ⊢
          rcases ht with ht | ht
          · exact Or.inl (h c t ht)
          · exact Or.inr ht
        · simp only [heff, AState.setVal] at ht ⊢
          exact h c t ht
      | _ =>
        first
          | (simp only [heff, AState.setVal, AState.joinProv] at ht ⊢
             rcases ht with ht | ht
             · exact Or.inl (h c t ht)
             · exact Or.inr ht)
          | (simp only [heff, AState.setVal] at ht ⊢
             exact h c t ht)
          | (by_cases hres : e.result = .none <;>
              simp only [heff, hres, if_true, if_false,
                AState.setVal] at ht ⊢
             · exact h c t ht
             · exact h c t ht)

theorem callTransfer_cells_subset_of_not_havoc {p : Prog}
    {s a : AState} {x : Nat} {e : Entry} {recv : Option Nat}
    {ctx : CtxVal} {c : ACell} {t : Token}
    (hcond : recv ≠ none ∨ e.recv = .none)
    (hc : ∀ c' u, s.cells c' u → a.cells c' u)
    (ht : (callTransfer p s x e recv ctx).cells c t) :
    (callTransfer p a x e recv ctx).cells c t :=
  callTransfer_cells_mono_of_not_havoc hcond hc ht

/-- A transfer's cells are monotone in the state, where the
smaller state is closed: a store's address holds its place's
token there, and no other form replaces a cell. -/
theorem transfer_cells_mono {p : Prog} {s s' : AState} {x : Nat}
    (hs : Closed p s) (h : s.le s') {c : ACell} {t : Token}
    (ht : (transfer p s x).cells c t) :
    (transfer p s' x).cells c t := by
  unfold transfer at ht ⊢
  cases hop : p.ops[x]? with
  | none =>
    simp only [hop] at ht ⊢
    exact h.2.1 c t ht
  | some op =>
    cases op with
    | unknown =>
      simp only [hop, AState.setCtx, AState.setVal] at ht ⊢
      exact (havoc_mono h).2.1 c t ht
    | call ei recv fresh =>
      cases hcat : catalog[ei]? with
      | none =>
        simp only [hop, hcat, AState.setVal] at ht ⊢
        exact (havoc_mono h).2.1 c t ht
      | some e =>
        simp only [hop, hcat] at ht ⊢
        by_cases hhavoc : recv = none ∧ e.recv ≠ .none
        · obtain ⟨rfl, hrecv⟩ := hhavoc
          cases he : e.recv
          · exact absurd he hrecv
          all_goals
            unfold callTransfer at ht ⊢
            simp only [he, AState.setVal] at ht ⊢
            exact (havoc_mono h).2.1 c t ht
        · have hcond : recv ≠ none ∨ e.recv = .none := by
            by_cases hr : recv = none
            · right
              by_cases he : e.recv = .none
              · exact he
              · exact absurd ⟨hr, he⟩ hhavoc
            · exact Or.inl hr
          exact callTransfer_cells_mono_of_not_havoc hcond h.2.1 ht
    | store a v =>
      simp only [hop] at ht ⊢
      exact (storeTokens_mono hs h (fun t ht => h.1 v t ht)).2.1 c t ht
    | root known =>
      cases known with
      | true =>
        simp only [hop, AState.setVal] at ht ⊢
        rcases ht with ht | ht
        · exact Or.inl (h.2.1 c t ht)
        · exact Or.inr ht
      | false =>
        simp only [hop] at ht ⊢
        exact h.2.1 c t ht
    | _ =>
      simp only [hop, AState.setVal, AState.setCtx] at ht ⊢
      exact h.2.1 c t ht

/-- A transfer's cell token is in the next point's state. -/
theorem sequential_cells_le_abstractStates {p : Prog} {b i x : Nat}
    {c : ACell} {t : Token} (hx : (instrsOf p b)[i]? = some x)
    (ht : (transfer p (abstractStates p (b, i)) x).cells c t) :
    (abstractStates p (b, i + 1)).cells c t :=
  component_le_abstractStates
    (comp := fun X => { AState.bot with
      cells := (transfer p (X (b, i)) x).cells })
    (fun X hX => ⟨fun v u hu => False.elim hu,
      fun c' u hu => transfer_cells_mono (closed_abstractStates p (b, i))
        (abstractStates_le_preFix hX (b, i)) hu,
      fun o q hq => False.elim hq,
      fun v k hk => False.elim hk,
      fun v hv => False.elim hv⟩)
    (fun X => ⟨fun v u hu => False.elim hu,
      fun c' u hu => (sequential_le_flow hx).2.1 c' u hu,
      fun o q hq => False.elim hq,
      fun v k hk => False.elim hk,
      fun v hv => False.elim hv⟩) |>.2.1 c t ht

/-- Where a closure entry state's token comes from, with the
component point named. -/
theorem closureEntryState_vals_cases {p : Prog} {X : Point → AState}
    {e y : Nat} {t : Token} (h : (closureEntryState p X e).vals y t) :
    ∃ pt, (X pt).vals y t ∧
      (pt ∈ pointsOf p (fun op => op == .callFn e) ∨
        ((pointsOf p (fun op => op == .deferFn e)).isEmpty = false ∧
          ∃ b, pt = exitPoint p b ∧
            (b ∈ (List.range p.blocks.length).filter
                (fun b => !(p.cloOf b) && (p.succsOf b).isEmpty) ∨
              b ∈ (closureEntries p).flatMap (bodyBlocks p))) ∨
        (p.escaping e = true ∧ pt ∈ allPoints p)) := by
  unfold closureEntryState at h
  simp only [AState.join] at h
  rcases h with (h | h) | h
  · obtain ⟨s, hs, hst⟩ := joinList_vals_mem h
    obtain ⟨pt, hpt, rfl⟩ := List.mem_map.mp hs
    exact ⟨pt, hst, Or.inl hpt⟩
  · by_cases hempty :
        (pointsOf p fun op => op == .deferFn e).isEmpty
    · simp only [hempty, if_true, AState.bot] at h
    · have hne : (pointsOf p fun op => op == .deferFn e).isEmpty =
          false := by
        cases hb : (pointsOf p fun op => op == .deferFn e).isEmpty with
        | false => rfl
        | true => exact absurd hb hempty
      simp only [hne, if_false, AState.join] at h
      rcases h with h | h
      · obtain ⟨b, hb, hbt⟩ := exitsJoin_vals_mem h
        exact ⟨exitPoint p b, hbt, Or.inr (Or.inl ⟨hne, b, rfl,
          Or.inl hb⟩)⟩
      · obtain ⟨b, hb, hbt⟩ := exitsJoin_vals_mem h
        exact ⟨exitPoint p b, hbt, Or.inr (Or.inl ⟨hne, b, rfl,
          Or.inr hb⟩)⟩
  · by_cases hesc : p.escaping e
    · simp only [hesc, if_true] at h
      obtain ⟨s, hs, hst⟩ := joinList_vals_mem h
      obtain ⟨pt, hpt, rfl⟩ := List.mem_map.mp hs
      exact ⟨pt, hst, Or.inr (Or.inr ⟨hesc, hpt⟩)⟩
    · simp only [hesc, Bool.false_eq_true, if_false, AState.bot] at h

theorem closureEntryState_cells_cases {p : Prog} {X : Point → AState}
    {e : Nat} {c : ACell} {t : Token}
    (h : (closureEntryState p X e).cells c t) :
    ∃ pt, (X pt).cells c t ∧
      (pt ∈ pointsOf p (fun op => op == .callFn e) ∨
        ((pointsOf p (fun op => op == .deferFn e)).isEmpty = false ∧
          ∃ b, pt = exitPoint p b ∧
            (b ∈ (List.range p.blocks.length).filter
                (fun b => !(p.cloOf b) && (p.succsOf b).isEmpty) ∨
              b ∈ (closureEntries p).flatMap (bodyBlocks p))) ∨
        (p.escaping e = true ∧ pt ∈ allPoints p)) := by
  unfold closureEntryState at h
  simp only [AState.join] at h
  rcases h with (h | h) | h
  · obtain ⟨s, hs, hst⟩ := joinList_cells_mem h
    obtain ⟨pt, hpt, rfl⟩ := List.mem_map.mp hs
    exact ⟨pt, hst, Or.inl hpt⟩
  · by_cases hempty :
        (pointsOf p fun op => op == .deferFn e).isEmpty
    · simp only [hempty, if_true, AState.bot] at h
    · have hne : (pointsOf p fun op => op == .deferFn e).isEmpty =
          false := by
        cases hb : (pointsOf p fun op => op == .deferFn e).isEmpty with
        | false => rfl
        | true => exact absurd hb hempty
      simp only [hne, if_false, AState.join] at h
      rcases h with h | h
      · obtain ⟨b, hb, hbt⟩ := exitsJoin_cells_mem h
        exact ⟨exitPoint p b, hbt, Or.inr (Or.inl ⟨hne, b, rfl,
          Or.inl hb⟩)⟩
      · obtain ⟨b, hb, hbt⟩ := exitsJoin_cells_mem h
        exact ⟨exitPoint p b, hbt, Or.inr (Or.inl ⟨hne, b, rfl,
          Or.inr hb⟩)⟩
  · by_cases hesc : p.escaping e
    · simp only [hesc, if_true] at h
      obtain ⟨s, hs, hst⟩ := joinList_cells_mem h
      obtain ⟨pt, hpt, rfl⟩ := List.mem_map.mp hs
      exact ⟨pt, hst, Or.inr (Or.inr ⟨hesc, hpt⟩)⟩
    · simp only [hesc, Bool.false_eq_true, if_false, AState.bot] at h

theorem closureEntryState_defs_cases {p : Prog} {X : Point → AState}
    {e y : Nat} (h : (closureEntryState p X e).defs y) :
    ∃ pt, (X pt).defs y ∧
      (pt ∈ pointsOf p (fun op => op == .callFn e) ∨
        ((pointsOf p (fun op => op == .deferFn e)).isEmpty = false ∧
          ∃ b, pt = exitPoint p b ∧
            (b ∈ (List.range p.blocks.length).filter
                (fun b => !(p.cloOf b) && (p.succsOf b).isEmpty) ∨
              b ∈ (closureEntries p).flatMap (bodyBlocks p))) ∨
        (p.escaping e = true ∧ pt ∈ allPoints p)) := by
  unfold closureEntryState at h
  simp only [AState.join] at h
  rcases h with (h | h) | h
  · obtain ⟨s, hs, hst⟩ := joinList_defs_mem h
    obtain ⟨pt, hpt, rfl⟩ := List.mem_map.mp hs
    exact ⟨pt, hst, Or.inl hpt⟩
  · by_cases hempty :
        (pointsOf p fun op => op == .deferFn e).isEmpty
    · simp only [hempty, if_true, AState.bot] at h
    · have hne : (pointsOf p fun op => op == .deferFn e).isEmpty =
          false := by
        cases hb : (pointsOf p fun op => op == .deferFn e).isEmpty with
        | false => rfl
        | true => exact absurd hb hempty
      simp only [hne, if_false, AState.join] at h
      rcases h with h | h
      · obtain ⟨b, hb, hbt⟩ := exitsJoin_defs_mem h
        exact ⟨exitPoint p b, hbt, Or.inr (Or.inl ⟨hne, b, rfl,
          Or.inl hb⟩)⟩
      · obtain ⟨b, hb, hbt⟩ := exitsJoin_defs_mem h
        exact ⟨exitPoint p b, hbt, Or.inr (Or.inl ⟨hne, b, rfl,
          Or.inr hb⟩)⟩
  · by_cases hesc : p.escaping e
    · simp only [hesc, if_true] at h
      obtain ⟨s, hs, hst⟩ := joinList_defs_mem h
      obtain ⟨pt, hpt, rfl⟩ := List.mem_map.mp hs
      exact ⟨pt, hst, Or.inr (Or.inr ⟨hesc, hpt⟩)⟩
    · simp only [hesc, Bool.false_eq_true, if_false, AState.bot] at h

/-- Where a token in the flow at a point comes from, with the
component point named: a called body's exit, an escaping body's
exit, a predecessor's exit, or a closure entry's component. -/
theorem flow_vals_cases_refined {p : Prog} {X : Point → AState}
    {pt : Point} {y : Nat} {t : Token}
    (h : (flow p X pt).vals y t) :
    derivedVals p (X pt) y t ∨
    (∃ b i x, pt = (b, i + 1) ∧ (instrsOf p b)[i]? = some x ∧
      (transfer p (X (b, i)) x).vals y t) ∨
    (∃ b i x e, pt = (b, i + 1) ∧ (instrsOf p b)[i]? = some x ∧
      p.ops[x]? = some (.callFn e) ∧
      ∃ bb ∈ bodyBlocks p e, (X (exitPoint p bb)).vals y t) ∨
    (∃ b, pt = (b, 0) ∧
      ((∃ q ∈ ((p.blocks[b]?).map (·.preds)).getD [],
          (enterBlock p q b (X (exitPoint p q))).vals y t) ∨
        ((closureEntries p).contains b = true ∧
          (closureEntryState p X b).vals y t))) ∨
    ∃ bb ∈ ((closureEntries p).filter (p.escaping ·)).flatMap
        (bodyBlocks p), (X (exitPoint p bb)).vals y t := by
  obtain ⟨b, i⟩ := pt
  unfold flow at h
  simp only [AState.join, derivedState] at h
  rcases h with (((h | h) | h) | h) | h
  · exact Or.inl h
  · by_cases hpt : (b, i) = (0, 0)
    · simp only [hpt, if_true] at h
      cases h
    · simp only [hpt, if_false] at h
      cases h
  · cases i with
    | zero => cases h
    | succ i =>
      cases hx : (instrsOf p b)[i]? with
      | none =>
        simp only [hx] at h
        cases h
      | some x =>
        simp only [hx] at h
        cases hop : p.ops[x]? with
        | some op =>
          cases op with
          | callFn e =>
            simp only [hop, AState.join] at h
            rcases h with h | h
            · exact Or.inr (Or.inl ⟨b, i, x, rfl, hx, h⟩)
            · obtain ⟨bb, hbb, hbt⟩ := exitsJoin_vals_mem h
              exact Or.inr (Or.inr (Or.inl
                ⟨b, i, x, e, rfl, hx, hop, bb, hbb, hbt⟩))
          | _ =>
            simp only [hop] at h
            exact Or.inr (Or.inl ⟨b, i, x, rfl, hx, h⟩)
        | none =>
          simp only [hop] at h
          exact Or.inr (Or.inl ⟨b, i, x, rfl, hx, h⟩)
  · cases i with
    | zero =>
      by_cases hclo : (closureEntries p).contains b
      · simp only [hclo, if_true, AState.join] at h
        rcases h with h | h
        · obtain ⟨s, hs, hst⟩ := joinList_vals_mem h
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs
          exact Or.inr (Or.inr (Or.inr (Or.inl
            ⟨b, rfl, Or.inl ⟨q, hq, hst⟩⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl
            ⟨b, rfl, Or.inr ⟨hclo, h⟩⟩)))
      · simp only [hclo, Bool.false_eq_true, if_false] at h
        obtain ⟨s, hs, hst⟩ := joinList_vals_mem h
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs
        exact Or.inr (Or.inr (Or.inr (Or.inl
          ⟨b, rfl, Or.inl ⟨q, hq, hst⟩⟩)))
    | succ i => cases h
  · unfold escapingWrites at h
    obtain ⟨bb, hbb, hbt⟩ := exitsJoin_vals_mem h
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨bb, hbb, hbt⟩)))

theorem flow_cells_cases_refined {p : Prog} {X : Point → AState}
    {pt : Point} {c : ACell} {t : Token}
    (h : (flow p X pt).cells c t) :
    (∃ b i x, pt = (b, i + 1) ∧ (instrsOf p b)[i]? = some x ∧
      (transfer p (X (b, i)) x).cells c t) ∨
    (∃ b i x e, pt = (b, i + 1) ∧ (instrsOf p b)[i]? = some x ∧
      p.ops[x]? = some (.callFn e) ∧
      ∃ bb ∈ bodyBlocks p e, (X (exitPoint p bb)).cells c t) ∨
    (∃ b, pt = (b, 0) ∧
      ((∃ q ∈ ((p.blocks[b]?).map (·.preds)).getD [],
          (enterBlock p q b (X (exitPoint p q))).cells c t) ∨
        ((closureEntries p).contains b = true ∧
          (closureEntryState p X b).cells c t))) ∨
    (pt = (0, 0) ∧ initialState.cells c t) ∨
    ∃ bb ∈ ((closureEntries p).filter (p.escaping ·)).flatMap
        (bodyBlocks p), (X (exitPoint p bb)).cells c t := by
  obtain ⟨b, i⟩ := pt
  unfold flow at h
  simp only [AState.join, derivedState, AState.bot] at h
  rcases h with (((h | h) | h) | h) | h
  · cases h
  · by_cases hpt : (b, i) = (0, 0)
    · simp only [hpt, if_true] at h
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hpt, h⟩)))
    · simp only [hpt, if_false] at h
  · cases i with
    | zero => cases h
    | succ i =>
      cases hx : (instrsOf p b)[i]? with
      | none =>
        simp only [hx, AState.bot] at h
      | some x =>
        simp only [hx] at h
        cases hop : p.ops[x]? with
        | some op =>
          cases op with
          | callFn e =>
            simp only [hop, AState.join] at h
            rcases h with h | h
            · exact Or.inl ⟨b, i, x, rfl, hx, h⟩
            · obtain ⟨bb, hbb, hbt⟩ := exitsJoin_cells_mem h
              exact Or.inr (Or.inl
                ⟨b, i, x, e, rfl, hx, hop, bb, hbb, hbt⟩)
          | _ =>
            simp only [hop] at h
            exact Or.inl ⟨b, i, x, rfl, hx, h⟩
        | none =>
          simp only [hop] at h
          exact Or.inl ⟨b, i, x, rfl, hx, h⟩
  · cases i with
    | zero =>
      by_cases hclo : (closureEntries p).contains b
      · simp only [hclo, if_true, AState.join] at h
        rcases h with h | h
        · obtain ⟨s, hs, hst⟩ := joinList_cells_mem h
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs
          exact Or.inr (Or.inr (Or.inl
            ⟨b, rfl, Or.inl ⟨q, hq, hst⟩⟩))
        · exact Or.inr (Or.inr (Or.inl
            ⟨b, rfl, Or.inr ⟨hclo, h⟩⟩))
      · simp only [hclo, Bool.false_eq_true, if_false] at h
        obtain ⟨s, hs, hst⟩ := joinList_cells_mem h
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs
        exact Or.inr (Or.inr (Or.inl ⟨b, rfl, Or.inl ⟨q, hq, hst⟩⟩))
    | succ i => cases h
  · unfold escapingWrites at h
    obtain ⟨bb, hbb, hbt⟩ := exitsJoin_cells_mem h
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨bb, hbb, hbt⟩)))

theorem flow_defs_cases_refined {p : Prog} {X : Point → AState}
    {pt : Point} {y : Nat} (h : (flow p X pt).defs y) :
    derivedDefs p (X pt) y ∨
    (∃ b i x, pt = (b, i + 1) ∧ (instrsOf p b)[i]? = some x ∧
      (transfer p (X (b, i)) x).defs y) ∨
    (∃ b i x e, pt = (b, i + 1) ∧ (instrsOf p b)[i]? = some x ∧
      p.ops[x]? = some (.callFn e) ∧
      ∃ bb ∈ bodyBlocks p e, (X (exitPoint p bb)).defs y) ∨
    (∃ b, pt = (b, 0) ∧
      ((∃ q ∈ ((p.blocks[b]?).map (·.preds)).getD [],
          (enterBlock p q b (X (exitPoint p q))).defs y) ∨
        ((closureEntries p).contains b = true ∧
          (closureEntryState p X b).defs y))) ∨
    ∃ bb ∈ ((closureEntries p).filter (p.escaping ·)).flatMap
        (bodyBlocks p), (X (exitPoint p bb)).defs y := by
  obtain ⟨b, i⟩ := pt
  unfold flow at h
  simp only [AState.join, derivedState] at h
  rcases h with (((h | h) | h) | h) | h
  · exact Or.inl h
  · by_cases hpt : (b, i) = (0, 0)
    · simp only [hpt, if_true] at h
      cases h
    · simp only [hpt, if_false] at h
      cases h
  · cases i with
    | zero => cases h
    | succ i =>
      cases hx : (instrsOf p b)[i]? with
      | none =>
        simp only [hx] at h
        cases h
      | some x =>
        simp only [hx] at h
        cases hop : p.ops[x]? with
        | some op =>
          cases op with
          | callFn e =>
            simp only [hop, AState.join] at h
            rcases h with h | h
            · exact Or.inr (Or.inl ⟨b, i, x, rfl, hx, h⟩)
            · obtain ⟨bb, hbb, hbt⟩ := exitsJoin_defs_mem h
              exact Or.inr (Or.inr (Or.inl
                ⟨b, i, x, e, rfl, hx, hop, bb, hbb, hbt⟩))
          | _ =>
            simp only [hop] at h
            exact Or.inr (Or.inl ⟨b, i, x, rfl, hx, h⟩)
        | none =>
          simp only [hop] at h
          exact Or.inr (Or.inl ⟨b, i, x, rfl, hx, h⟩)
  · cases i with
    | zero =>
      by_cases hclo : (closureEntries p).contains b
      · simp only [hclo, if_true, AState.join] at h
        rcases h with h | h
        · obtain ⟨s, hs, hst⟩ := joinList_defs_mem h
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs
          exact Or.inr (Or.inr (Or.inr (Or.inl
            ⟨b, rfl, Or.inl ⟨q, hq, hst⟩⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl
            ⟨b, rfl, Or.inr ⟨hclo, h⟩⟩)))
      · simp only [hclo, Bool.false_eq_true, if_false] at h
        obtain ⟨s, hs, hst⟩ := joinList_defs_mem h
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs
        exact Or.inr (Or.inr (Or.inr (Or.inl
          ⟨b, rfl, Or.inl ⟨q, hq, hst⟩⟩)))
    | succ i => cases h
  · unfold escapingWrites at h
    obtain ⟨bb, hbb, hbt⟩ := exitsJoin_defs_mem h
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨bb, hbb, hbt⟩)))

/-- A transfer's cell token carries to a state whose values,
cells and definedness include the first state's: a strong store
there replaces with the stored value's token, which the first
state's weak join already held. -/
theorem transfer_cells_subset_of_addr_token {p : Prog} {s a : AState}
    {x : Nat} {c : ACell} {t : Token}
    (hv : ∀ v u, s.vals v u → a.vals v u)
    (hc : ∀ c u, s.cells c u → a.cells c u)
    (hd : ∀ v, s.defs v → a.defs v)
    (haddr : ∀ a' v, p.ops[x]? = some (.store a' v) →
      ∃ u, s.vals a' u)
    (h : (transfer p s x).cells c t) :
    (transfer p a x).cells c t := by
  have hhavoc : (havoc p s).cells c t → (havoc p a).cells c t := by
    intro hh
    rcases havoc_cells_cases hh with hh | ⟨hw, rfl⟩
    · exact Or.inl (hc c t hh)
    · refine Or.inr ⟨?_, rfl⟩
      rcases hw with ⟨c', hreach, hcover⟩ | hreach
      · exact Or.inl ⟨c', ReachTok_subset hv hc hd hreach, hcover⟩
      · exact Or.inr (ReachTok_subset hv hc hd hreach)
  unfold transfer at h ⊢
  cases hop : p.ops[x]? with
  | none =>
    simp only [hop] at h ⊢
    exact hc c t h
  | some op =>
    cases op with
    | unknown =>
      simp only [hop, AState.setCtx, AState.setVal] at h ⊢
      exact hhavoc h
    | call ei recv fresh =>
      cases hcat : catalog[ei]? with
      | none =>
        simp only [hop, hcat, AState.setVal] at h ⊢
        exact hhavoc h
      | some e =>
        simp only [hop, hcat] at h ⊢
        by_cases hhav : recv = none ∧ e.recv ≠ .none
        · obtain ⟨rfl, hrecv⟩ := hhav
          cases he : e.recv
          · exact absurd he hrecv
          all_goals
            unfold callTransfer at h ⊢
            simp only [he, AState.setVal] at h ⊢
            exact hhavoc h
        · have hcond : recv ≠ none ∨ e.recv = .none := by
            by_cases hr : recv = none
            · right
              by_cases he : e.recv = .none
              · exact he
              · exact absurd ⟨hr, he⟩ hhav
            · exact Or.inl hr
          exact callTransfer_cells_subset_of_not_havoc hcond hc h
    | store a' v =>
      simp only [hop] at h ⊢
      unfold storeTokens at h ⊢
      cases hstrong : strongStore p a' with
      | none =>
        simp only [hstrong] at h ⊢
        rcases h with h | ⟨c', haddr, hcover, hvt⟩ | ⟨hu, hvt⟩
        · exact Or.inl (hc c t h)
        · exact Or.inr (Or.inl ⟨c', hv a' _ haddr, hcover,
            hv v t hvt⟩)
        · rcases hu with hu | hu
          · exact Or.inr (Or.inr ⟨Or.inl (hv a' _ hu), hv v t hvt⟩)
          · exact Or.inr (Or.inr ⟨Or.inr (hv a' _ hu), hv v t hvt⟩)
      | some c' =>
        simp only [hstrong] at h ⊢
        by_cases hs : c = c' ∧ ∀ u, s.vals a' u ↔ u = .addr c'
        · rw [if_pos hs] at h
          by_cases ha : c = c' ∧ ∀ u, a.vals a' u ↔ u = .addr c'
          · rw [if_pos ha]
            exact hv v t h
          · rw [if_neg ha]
            exact Or.inr (Or.inl ⟨c', hv a' _ ((hs.2 _).2 rfl),
              by rw [← hs.1]; exact cellCover_self p c, hv v t h⟩)
        · rw [if_neg hs] at h
          by_cases ha : c = c' ∧ ∀ u, a.vals a' u ↔ u = .addr c'
          · rw [if_pos ha]
            rcases h with h | ⟨c'', haddr, hcover, hvt⟩ | ⟨hu, hvt⟩
            · obtain ⟨u₀, hu₀⟩ := haddr a' v hop
              have hu₀' : u₀ = .addr c' :=
                (ha.2 u₀).1 (hv a' u₀ hu₀)
              have hcell : s.vals a' (.addr c') := hu₀' ▸ hu₀
              have hex : ∃ u, s.vals a' u ∧ u ≠ .addr c' := by
                by_cases hall : ∀ u, s.vals a' u → u = .addr c'
                · exact absurd ⟨ha.1, fun u =>
                    ⟨hall u, fun hEq => hEq ▸ hcell⟩⟩ hs
                · by_cases hex' : ∃ u, s.vals a' u ∧ u ≠ .addr c'
                  · exact hex'
                  · exfalso
                    apply hall
                    intro u huu
                    by_cases hEq : u = .addr c'
                    · exact hEq
                    · exact absurd ⟨u, huu, hEq⟩ hex'
              obtain ⟨u, huu, hne⟩ := hex
              exact absurd ((ha.2 u).1 (hv a' u huu)) hne
            · exact hv v t hvt
            · rcases hu with hu | hu
              · exact absurd ((ha.2 _).1 (hv a' _ hu)) (by simp)
              · exact absurd ((ha.2 _).1 (hv a' _ hu)) (by simp)
          · rw [if_neg ha]
            rcases h with h | ⟨c'', haddr, hcover, hvt⟩ | ⟨hu, hvt⟩
            · exact Or.inl (hc c t h)
            · exact Or.inr (Or.inl ⟨c'', hv a' _ haddr, hcover,
                hv v t hvt⟩)
            · rcases hu with hu | hu
              · exact Or.inr (Or.inr ⟨Or.inl (hv a' _ hu),
                  hv v t hvt⟩)
              · exact Or.inr (Or.inr ⟨Or.inr (hv a' _ hu),
                  hv v t hvt⟩)
    | root known =>
      cases known with
      | true =>
        simp only [hop, AState.setVal] at h ⊢
        rcases h with h | h
        · exact Or.inl (hc c t h)
        · exact Or.inr h
      | false =>
        simp only [hop] at h ⊢
        exact hc c t h
    | _ =>
      simp only [hop, AState.setVal, AState.setCtx] at h ⊢
      exact hc c t h

/-- A component point of a closure body's entry state: a call
point, a return or body exit where a deferred body runs, or any
point where an escaping body may run. -/
def ClosureComponent (p : Prog) (e : Nat) (pt : Point) : Prop :=
  pt ∈ pointsOf p (fun op => op == .callFn e) ∨
    ((pointsOf p (fun op => op == .deferFn e)).isEmpty = false ∧
      ∃ b, pt = exitPoint p b ∧
        (b ∈ (List.range p.blocks.length).filter
            (fun b => !(p.cloOf b) && (p.succsOf b).isEmpty) ∨
          b ∈ (closureEntries p).flatMap (bodyBlocks p))) ∨
    (p.escaping e = true ∧ pt ∈ allPoints p)

/- Where a token at a point comes from, as a derivation: a
derived id's base or argument, the state before a transfer, a
called or escaping body's exit, a predecessor's edge, or a
closure entry's component.  A leaf is a token a transfer itself
makes: unknown, nil, or its own site's object or address.  The
derivation is what a holder's token is traced back along to a
witness the run holds.  Value and cell tokens are one family,
indexed by which they are. -/
inductive Support (p : Prog) :
    Point → (Nat × Token) ⊕ (ACell × Token) → Prop where
  | valDerivedRoot {pt : Point} {x : Nat} {known : Bool}
      (hop : p.ops[x]? = some (.root known)) :
      Support p pt (.inl (x,
        .addr ⟨if known then .site x else .unknown x (.other 0),
          []⟩))
  | valDerivedField {pt : Point} {x base k : Nat} {t₀ t : Token}
      (hop : p.ops[x]? = some (.fieldAddr base k))
      (hsel : selTokens (fun u => u = t₀) (.fld k) t)
      (h : Support p pt (.inl (base, t₀))) :
      Support p pt (.inl (x, t))
  | valDerivedIndex {pt : Point} {x base : Nat} {ix : Ix}
      {t₀ t : Token} (hop : p.ops[x]? = some (.indexAddr base ix))
      (hsel : selTokens (fun u => u = t₀) (.elem ix) t)
      (h : Support p pt (.inl (base, t₀))) :
      Support p pt (.inl (x, t))
  | valDerivedLitParam {pt : Point} {x a : Nat} {args : List Nat}
      {t : Token} (hop : p.ops[x]? = some (.litParam args))
      (ha : a ∈ args) (h : Support p pt (.inl (a, t))) :
      Support p pt (.inl (x, t))
  | valSequentialVal {b i x y v : Nat} {t : Token}
      (hx : (instrsOf p b)[i]? = some x)
      (hres : y = x ∨ ∃ param arg,
        p.ops[x]? = some (.litCall param arg) ∧ y = param)
      (h : Support p (b, i) (.inl (v, t)))
      (ht : (transfer p (abstractStates p (b, i)) x).vals y t) :
      Support p (b, i + 1) (.inl (y, t))
  | valSequentialCell {b i x y : Nat} {c : ACell} {t : Token}
      (hx : (instrsOf p b)[i]? = some x)
      (hres : y = x ∨ ∃ param arg,
        p.ops[x]? = some (.litCall param arg) ∧ y = param)
      (h : Support p (b, i) (.inr (c, t)))
      (ht : (transfer p (abstractStates p (b, i)) x).vals y t) :
      Support p (b, i + 1) (.inl (y, t))
  | valSequentialLeaf {b i x y : Nat} {t : Token}
      (hx : (instrsOf p b)[i]? = some x)
      (hres : y = x ∨ ∃ param arg,
        p.ops[x]? = some (.litCall param arg) ∧ y = param)
      (ht : (transfer p (abstractStates p (b, i)) x).vals y t)
      (hleaf : t = .unknown ∨ t = .nil ∨ t = .obj (.site x) ∨
        t = .addr ⟨.site x, []⟩) :
      Support p (b, i + 1) (.inl (y, t))
  | valSequentialSame {b i x y : Nat} {t : Token}
      (hx : (instrsOf p b)[i]? = some x)
      (h : Support p (b, i) (.inl (y, t)))
      (ht : (transfer p (abstractStates p (b, i)) x).vals y t) :
      Support p (b, i + 1) (.inl (y, t))
  | valCallFnBody {b i x e bb y : Nat} {t : Token}
      (hx : (instrsOf p b)[i]? = some x)
      (hop : p.ops[x]? = some (.callFn e))
      (hbb : bb ∈ bodyBlocks p e)
      (h : Support p (exitPoint p bb) (.inl (y, t))) :
      Support p (b, i + 1) (.inl (y, t))
  | valEnter {q b y c : Nat} {t : Token}
      (hq : q ∈ ((p.blocks[b]?).map (·.preds)).getD [])
      (hrel : ∀ s : AState, s.vals c t →
        (enterBlock p q b s).vals y t)
      (hphi : y ∈ phisOf p b ∨ c = y)
      (h : Support p (exitPoint p q) (.inl (c, t))) :
      Support p (b, 0) (.inl (y, t))
  | valClosure {e y : Nat} {pt : Point} {t : Token}
      (he : e ∈ closureEntries p) (hcomp : ClosureComponent p e pt)
      (h : Support p pt (.inl (y, t))) :
      Support p (e, 0) (.inl (y, t))
  | valEscaping {pt : Point} {bb y : Nat} {t : Token}
      (hbb : bb ∈ ((closureEntries p).filter
        (p.escaping ·)).flatMap (bodyBlocks p))
      (h : Support p (exitPoint p bb) (.inl (y, t))) :
      Support p pt (.inl (y, t))
  | cellInitial {c : ACell} (hobj : c.obj.isUnknown = true) :
      Support p (0, 0) (.inr (c, .unknown))
  | cellSequentialCell {b i x : Nat} {c c₀ : ACell} {t : Token}
      (hx : (instrsOf p b)[i]? = some x)
      (h : Support p (b, i) (.inr (c₀, t)))
      (ht : (transfer p (abstractStates p (b, i)) x).cells c t) :
      Support p (b, i + 1) (.inr (c, t))
  | cellSequentialVal {b i x v : Nat} {c : ACell} {t : Token}
      (hx : (instrsOf p b)[i]? = some x)
      (h : Support p (b, i) (.inl (v, t)))
      (ht : (transfer p (abstractStates p (b, i)) x).cells c t) :
      Support p (b, i + 1) (.inr (c, t))
  | cellSequentialLeaf {b i x : Nat} {c : ACell} {t : Token}
      (hx : (instrsOf p b)[i]? = some x)
      (ht : (transfer p (abstractStates p (b, i)) x).cells c t)
      (hleaf : t = .unknown ∨ t = .nil) :
      Support p (b, i + 1) (.inr (c, t))
  | cellCallFnBody {b i x e bb : Nat} {c : ACell} {t : Token}
      (hx : (instrsOf p b)[i]? = some x)
      (hop : p.ops[x]? = some (.callFn e))
      (hbb : bb ∈ bodyBlocks p e)
      (h : Support p (exitPoint p bb) (.inr (c, t))) :
      Support p (b, i + 1) (.inr (c, t))
  | cellEnter {q b : Nat} {c : ACell} {t : Token}
      (hq : q ∈ ((p.blocks[b]?).map (·.preds)).getD [])
      (h : Support p (exitPoint p q) (.inr (c, t))) :
      Support p (b, 0) (.inr (c, t))
  | cellClosure {e : Nat} {pt : Point} {c : ACell} {t : Token}
      (he : e ∈ closureEntries p) (hcomp : ClosureComponent p e pt)
      (h : Support p pt (.inr (c, t))) :
      Support p (e, 0) (.inr (c, t))
  | cellEscaping {pt : Point} {bb : Nat} {c : ACell} {t : Token}
      (hbb : bb ∈ ((closureEntries p).filter
        (p.escaping ·)).flatMap (bodyBlocks p))
      (h : Support p (exitPoint p bb) (.inr (c, t))) :
      Support p pt (.inr (c, t))

/-- A value token's support derivation. -/
abbrev ValSupport (p : Prog) (pt : Point) (y : Nat) (t : Token) :
    Prop :=
  Support p pt (.inl (y, t))

/-- A cell token's support derivation. -/
abbrev CellSupport (p : Prog) (pt : Point) (c : ACell) (t : Token) :
    Prop :=
  Support p pt (.inr (c, t))

/-- A component point's token is in the closure entry state. -/
theorem closureEntryState_vals_of_component {p : Prog} {e y : Nat}
    {pt : Point} {t : Token} (hcomp : ClosureComponent p e pt)
    (h : (abstractStates p pt).vals y t) :
    (closureEntryState p (abstractStates p) e).vals y t := by
  rcases hcomp with hcomp | ⟨hne, b, rfl, hb⟩ | ⟨hesc, hpt⟩
  · exact AState.le_trans
      (AState.le_joinList_of_mem
        (List.mem_map.mpr ⟨pt, hcomp, rfl⟩))
      (called_le_closureEntryState p (abstractStates p) e) |>.1 y t h
  · have hexits : ∀ bs : List Nat, b ∈ bs →
        (exitsJoin p (abstractStates p) bs).vals y t := by
      intro bs hb
      unfold exitsJoin
      exact (AState.le_joinList_of_mem
        (List.mem_map.mpr ⟨b, hb, rfl⟩)).1 y t h
    have hdef := deferred_le_closureEntryState (p := p)
      (X := abstractStates p) (e := e) hne
    rcases hb with hb | hb
    · exact AState.le_trans (AState.le_join_left _ _) hdef |>.1 y t
        (hexits _ hb)
    · exact AState.le_trans (AState.le_join_right _ _) hdef |>.1 y t
        (hexits _ hb)
  · exact AState.le_trans
      (AState.le_joinList_of_mem
        (List.mem_map.mpr ⟨pt, hpt, rfl⟩))
      (escaping_le_closureEntryState hesc) |>.1 y t h

theorem closureEntryState_cells_of_component {p : Prog} {e : Nat}
    {pt : Point} {c : ACell} {t : Token}
    (hcomp : ClosureComponent p e pt)
    (h : (abstractStates p pt).cells c t) :
    (closureEntryState p (abstractStates p) e).cells c t := by
  rcases hcomp with hcomp | ⟨hne, b, rfl, hb⟩ | ⟨hesc, hpt⟩
  · exact AState.le_trans
      (AState.le_joinList_of_mem
        (List.mem_map.mpr ⟨pt, hcomp, rfl⟩))
      (called_le_closureEntryState p (abstractStates p) e) |>.2.1 c t h
  · have hexits : ∀ bs : List Nat, b ∈ bs →
        (exitsJoin p (abstractStates p) bs).cells c t := by
      intro bs hb
      unfold exitsJoin
      exact (AState.le_joinList_of_mem
        (List.mem_map.mpr ⟨b, hb, rfl⟩)).2.1 c t h
    have hdef := deferred_le_closureEntryState (p := p)
      (X := abstractStates p) (e := e) hne
    rcases hb with hb | hb
    · exact AState.le_trans (AState.le_join_left _ _) hdef |>.2.1 c t
        (hexits _ hb)
    · exact AState.le_trans (AState.le_join_right _ _) hdef |>.2.1 c t
        (hexits _ hb)
  · exact AState.le_trans
      (AState.le_joinList_of_mem
        (List.mem_map.mpr ⟨pt, hpt, rfl⟩))
      (escaping_le_closureEntryState hesc) |>.2.1 c t h

theorem closureEntryState_defs_of_component {p : Prog} {e y : Nat}
    {pt : Point} (hcomp : ClosureComponent p e pt)
    (h : (abstractStates p pt).defs y) :
    (closureEntryState p (abstractStates p) e).defs y := by
  rcases hcomp with hcomp | ⟨hne, b, rfl, hb⟩ | ⟨hesc, hpt⟩
  · exact AState.le_trans
      (AState.le_joinList_of_mem
        (List.mem_map.mpr ⟨pt, hcomp, rfl⟩))
      (called_le_closureEntryState p (abstractStates p) e)
      |>.2.2.2.2 y h
  · have hexits : ∀ bs : List Nat, b ∈ bs →
        (exitsJoin p (abstractStates p) bs).defs y := by
      intro bs hb
      unfold exitsJoin
      exact (AState.le_joinList_of_mem
        (List.mem_map.mpr ⟨b, hb, rfl⟩)).2.2.2.2 y h
    have hdef := deferred_le_closureEntryState (p := p)
      (X := abstractStates p) (e := e) hne
    rcases hb with hb | hb
    · exact AState.le_trans (AState.le_join_left _ _) hdef
        |>.2.2.2.2 y (hexits _ hb)
    · exact AState.le_trans (AState.le_join_right _ _) hdef
        |>.2.2.2.2 y (hexits _ hb)
  · exact AState.le_trans
      (AState.le_joinList_of_mem
        (List.mem_map.mpr ⟨pt, hpt, rfl⟩))
      (escaping_le_closureEntryState hesc) |>.2.2.2.2 y h


theorem enterBlock_cells_of_mem_pred {p : Prog} {q b : Nat}
    {s : AState} (hq : q ∈ ((p.blocks[b]?).map (·.preds)).getD []) :
    (enterBlock p q b s).cells = s.cells := by
  cases hb : p.blocks[b]? with
  | none =>
    simp only [hb, Option.map_none, Option.getD_none] at hq
    cases hq
  | some blk =>
    unfold enterBlock
    simp only [hb]

/- A supported token is in the abstract state. -/
theorem Support.abstract {p : Prog} {pt : Point}
    {s : (Nat × Token) ⊕ (ACell × Token)} (h : Support p pt s) :
    match s with
    | .inl (y, t) => (abstractStates p pt).vals y t
    | .inr (c, t) => (abstractStates p pt).cells c t := by
  induction h with
  | valDerivedRoot hop =>
    rename_i pt x known
    apply (closed_abstractStates p _).1
    show derivedVals p (abstractStates p _) _ _
    cases known <;> simp [derivedVals, hop]
  | valDerivedField hop hsel _ ih =>
    apply (closed_abstractStates p _).1
    show derivedVals p (abstractStates p _) _ _
    unfold derivedVals
    simp only [hop]
    rcases hsel with ⟨c, rfl, rfl⟩ | ⟨o, rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩
    · exact Or.inl ⟨c, ih, rfl⟩
    · exact Or.inr (Or.inl ⟨o, ih, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨ih, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨ih, rfl⟩))
  | valDerivedIndex hop hsel _ ih =>
    apply (closed_abstractStates p _).1
    show derivedVals p (abstractStates p _) _ _
    unfold derivedVals
    simp only [hop]
    rcases hsel with ⟨c, rfl, rfl⟩ | ⟨o, rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩
    · exact Or.inl ⟨c, ih, rfl⟩
    · exact Or.inr (Or.inl ⟨o, ih, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨ih, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨ih, rfl⟩))
  | valDerivedLitParam hop ha _hsup ih =>
    apply (closed_abstractStates p _).1
    show derivedVals p (abstractStates p _) _ _
    unfold derivedVals
    simp only [hop]
    exact ⟨_, ha, ih⟩
  | valSequentialVal hx _ _ ht _ =>
    exact sequential_vals_le_abstractStates hx ht
  | valSequentialCell hx _ _ ht _ =>
    exact sequential_vals_le_abstractStates hx ht
  | valSequentialLeaf hx _ ht _ =>
    exact sequential_vals_le_abstractStates hx ht
  | valSequentialSame hx _ ht _ =>
    exact sequential_vals_le_abstractStates hx ht
  | valCallFnBody hx hop hbb _ ih =>
    have ih' : (abstractStates p _).vals _ _ := ih
    have hexits := (AState.le_joinList_of_mem
      ((List.mem_map (f := fun b => abstractStates p (exitPoint p b))).2 ⟨_, hbb, rfl⟩)).1 _ _ ih'
    exact AState.le_trans (AState.le_join_right _ _)
      (callFn_le_abstractStates hx hop) |>.1 _ _ hexits
  | valEnter hq hrel _ _ ih =>
    exact (enterBlock_le_abstractStates_of_pred hq).1 _ _
      (hrel _ ih)
  | valClosure he hcomp _ ih =>
    exact (closureEntry_le_abstractStates
      (List.contains_iff_mem.2 he)).1 _ _
      (closureEntryState_vals_of_component hcomp ih)
  | valEscaping hbb _ ih =>
    have ih' : (abstractStates p _).vals _ _ := ih
    have hesc := (AState.le_joinList_of_mem
      ((List.mem_map (f := fun b => abstractStates p (exitPoint p b))).2 ⟨_, hbb, rfl⟩)).1 _ _ ih'
    exact (escapingWrites_le_abstractStates p _).1 _ _ hesc
  | cellInitial hobj =>
    rename_i c
    exact (initial_le_abstractStates p).2.1 c .unknown ⟨hobj, rfl⟩
  | cellSequentialCell hx _ ht _ =>
    exact sequential_cells_le_abstractStates hx ht
  | cellSequentialVal hx _ ht _ =>
    exact sequential_cells_le_abstractStates hx ht
  | cellSequentialLeaf hx ht _ =>
    exact sequential_cells_le_abstractStates hx ht
  | cellCallFnBody hx hop hbb _ ih =>
    have ih' : (abstractStates p _).cells _ _ := ih
    have hexits := (AState.le_joinList_of_mem
      ((List.mem_map (f := fun b => abstractStates p (exitPoint p b))).2 ⟨_, hbb, rfl⟩)).2.1 _ _ ih'
    exact AState.le_trans (AState.le_join_right _ _)
      (callFn_le_abstractStates hx hop) |>.2.1 _ _ hexits
  | cellEnter hq _ ih =>
    exact (enterBlock_le_abstractStates_of_pred hq).2.1 _ _ (by
      rw [enterBlock_cells_of_mem_pred hq]
      exact ih)
  | cellClosure he hcomp _ ih =>
    exact (closureEntry_le_abstractStates
      (List.contains_iff_mem.2 he)).2.1 _ _
      (closureEntryState_cells_of_component hcomp ih)
  | cellEscaping hbb _ ih =>
    have ih' : (abstractStates p _).cells _ _ := ih
    have hesc := (AState.le_joinList_of_mem
      ((List.mem_map (f := fun b => abstractStates p (exitPoint p b))).2 ⟨_, hbb, rfl⟩)).2.1 _ _ ih'
    exact (escapingWrites_le_abstractStates p _).2.1 _ _ hesc

theorem ValSupport.abstract {p : Prog} {pt : Point} {y : Nat}
    {t : Token} (h : ValSupport p pt y t) :
    (abstractStates p pt).vals y t :=
  Support.abstract h

theorem CellSupport.abstract {p : Prog} {pt : Point} {c : ACell}
    {t : Token} (h : CellSupport p pt c t) :
    (abstractStates p pt).cells c t :=
  Support.abstract h

/-- The address token of a place is supported at every point, by
the chain of selections from its root. -/
theorem ValSupport.place_addr {p : Prog} {pt : Point} {a r : Nat}
    {path : List Sel} {known : Bool}
    (hplace : p.place a = some ⟨r, path⟩)
    (hroot : p.ops[r]? = some (.root known)) :
    ValSupport p pt a
      (.addr ⟨if known then .site r else .unknown r (.other 0),
        path⟩) := by
  have key : ∀ (f a r : Nat) (path : List Sel) (known : Bool),
      p.placeOf f a = some ⟨r, path⟩ →
      p.ops[r]? = some (.root known) →
      ValSupport p pt a
        (.addr ⟨if known then .site r else .unknown r (.other 0),
          path⟩) := by
    intro f
    induction f with
    | zero => intro a r path known h; simp [Prog.placeOf] at h
    | succ f ih =>
      intro a r path known hplace hroot
      unfold Prog.placeOf at hplace
      cases hop : p.ops[a]? with
      | none => simp [hop] at hplace
      | some op =>
        cases op with
        | root k =>
          simp only [hop, Option.some.injEq] at hplace
          obtain ⟨rfl, rfl⟩ := hplace
          rw [hop] at hroot
          simp only [Option.some.injEq, Op.root.injEq] at hroot
          subst hroot
          exact Support.valDerivedRoot hop
        | fieldAddr b k =>
          simp only [hop, Option.map_eq_some_iff] at hplace
          obtain ⟨⟨r', path'⟩, hb, hEq⟩ := hplace
          have hr : r' = r := congrArg Place.root hEq
          have hpath : path = path' ++ [.fld k] :=
            (congrArg Place.path hEq).symm
          subst hpath
          have hb' := ih b r' path' known hb (hr.symm ▸ hroot)
          rw [hr] at hb'
          exact Support.valDerivedField hop
            (Or.inl ⟨_, rfl, rfl⟩) hb'
        | indexAddr b ix =>
          simp only [hop, Option.map_eq_some_iff] at hplace
          obtain ⟨⟨r', path'⟩, hb, hEq⟩ := hplace
          have hr : r' = r := congrArg Place.root hEq
          have hpath : path = path' ++ [.elem ix] :=
            (congrArg Place.path hEq).symm
          subst hpath
          have hb' := ih b r' path' known hb (hr.symm ▸ hroot)
          rw [hr] at hb'
          exact Support.valDerivedIndex hop
            (Or.inl ⟨_, rfl, rfl⟩) hb'
        | _ => simp [hop] at hplace
  exact key p.ops.length a r path known hplace hroot

/-- A store's address holds a supported token, where the program
is well formed: every address names a place. -/
theorem ValSupport.store_addr {p : Prog} (hwf : p.wf = true)
    {pt : Point} {x a v : Nat}
    (hop : p.ops[x]? = some (.store a v)) :
    ∃ t, ValSupport p pt a t := by
  have hm := Prog.wf_mem hwf
  unfold Prog.wfMem at hm
  simp only [Bool.and_eq_true] at hm
  have hlt : x < p.ops.length := (List.getElem?_eq_some_iff.1 hop).1
  have hmem : p.ops[x] ∈ p.ops := List.getElem_mem hlt
  have hplace : (p.place a).isSome = true := by
    have h1 := List.all_eq_true.1 hm.1.1.1 _ hmem
    have hx : p.ops[x] = .store a v := by
      have := List.getElem?_eq_getElem hlt
      rw [hop] at this
      exact Option.some.inj this.symm
    rw [hx] at h1
    exact h1
  cases hp : p.place a with
  | none => simp [hp] at hplace
  | some place =>
    obtain ⟨r, path⟩ := place
    obtain ⟨known, hroot⟩ := place_root_op hp
    exact ⟨_, ValSupport.place_addr hp hroot⟩

/-- The state of supported tokens at a point, with the abstract
definedness: a pre-fixpoint of the flow equations, which is what
gives every abstract token a support derivation. -/
def supportState (p : Prog) (pt : Point) : AState :=
  { vals := fun y t => ValSupport p pt y t,
    cells := fun c t => CellSupport p pt c t,
    prov := fun _ _ => True,
    ctx := fun _ _ => True,
    defs := fun y => (abstractStates p pt).defs y }

theorem ValSupport.of_derived {p : Prog} {pt : Point} {y : Nat}
    {t : Token} (h : derivedVals p (supportState p pt) y t) :
    ValSupport p pt y t := by
  unfold derivedVals at h
  cases hop : p.ops[y]? with
  | none => simp [hop] at h
  | some op =>
    cases op with
    | root known =>
      simp only [hop] at h
      cases known with
      | true =>
        simp only [if_true] at h
        rw [h]
        exact Support.valDerivedRoot hop
      | false =>
        simp only [Bool.false_eq_true, if_false] at h
        rw [h]
        exact Support.valDerivedRoot hop
    | fieldAddr base k =>
      simp only [hop] at h
      rcases h with ⟨c, hc, rfl⟩ | ⟨o, ho, rfl⟩ | ⟨hu, rfl⟩ |
        ⟨hn, rfl⟩
      · exact Support.valDerivedField hop (Or.inl ⟨c, rfl, rfl⟩) hc
      · exact Support.valDerivedField hop
          (Or.inr (Or.inl ⟨o, rfl, rfl⟩)) ho
      · exact Support.valDerivedField hop
          (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) hu
      · exact Support.valDerivedField hop
          (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) hn
    | indexAddr base ix =>
      simp only [hop] at h
      rcases h with ⟨c, hc, rfl⟩ | ⟨o, ho, rfl⟩ | ⟨hu, rfl⟩ |
        ⟨hn, rfl⟩
      · exact Support.valDerivedIndex hop (Or.inl ⟨c, rfl, rfl⟩) hc
      · exact Support.valDerivedIndex hop
          (Or.inr (Or.inl ⟨o, rfl, rfl⟩)) ho
      · exact Support.valDerivedIndex hop
          (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) hu
      · exact Support.valDerivedIndex hop
          (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) hn
    | litParam args =>
      simp only [hop] at h
      obtain ⟨a, ha, harg⟩ := h
      exact Support.valDerivedLitParam hop ha harg
    | _ => simp [hop] at h

theorem abstract_defs_of_derived {p : Prog} {pt : Point} {y : Nat}
    (h : derivedDefs p (supportState p pt) y) :
    (abstractStates p pt).defs y := by
  apply (closed_abstractStates p pt).2.2.2.2
  show derivedDefs p (abstractStates p pt) y
  unfold derivedDefs at h ⊢
  cases hop : p.ops[y]? with
  | none => simp [hop] at h
  | some op =>
    cases op with
    | root known =>
      cases known with
      | true => simp [hop] at h
      | false => simp [hop]
    | fieldAddr base k =>
      simp only [hop] at h ⊢
      exact h
    | indexAddr base ix =>
      simp only [hop] at h ⊢
      exact h
    | litParam args =>
      simp only [hop] at h ⊢
      exact h
    | _ => simp [hop] at h

theorem enterBlock_vals_support {p : Prog} {q b y : Nat} {t : Token}
    (hq : q ∈ ((p.blocks[b]?).map (·.preds)).getD [])
    (h : (enterBlock p q b
      (supportState p (exitPoint p q))).vals y t) :
    ∃ c, ValSupport p (exitPoint p q) c t ∧
      (∀ s : AState, s.vals c t → (enterBlock p q b s).vals y t) ∧
      (y ∈ phisOf p b ∨ c = y) := by
  cases hb : p.blocks[b]? with
  | none =>
    simp only [hb, Option.map_none, Option.getD_none] at hq
    cases hq
  | some blk =>
    by_cases hy : y ∈ blk.phis
    · cases hop : p.ops[y]? with
      | none =>
        unfold enterBlock at h
        simp only [hb, hy, if_true, hop] at h
      | some op =>
        cases op with
        | phi edges =>
          cases hedge : edges[blk.preds.idxOf q]? with
          | none =>
            unfold enterBlock at h
            simp only [hb, hy, if_true, hop, hedge] at h
          | some c =>
            refine ⟨c, ?_, ?_, Or.inl ?_⟩
            · unfold enterBlock at h
              simpa only [supportState, hb, hy, if_true, hop, hedge] using h
            · intro s hs
              unfold enterBlock
              simp only [hb, hy, if_true, hop, hedge]
              exact hs
            · unfold phisOf
              rw [hb]
              exact hy
        | _ =>
          unfold enterBlock at h
          simp only [hb, hy, if_true, hop] at h
    · refine ⟨y, ?_, ?_, Or.inr rfl⟩
      · unfold enterBlock at h
        simpa only [supportState, hb, hy, if_false] using h
      · intro s hs
        unfold enterBlock
        simp only [hb, hy, if_false]
        exact hs

theorem enterBlock_defs_abstract {p : Prog} {q b y : Nat}
    (hq : q ∈ ((p.blocks[b]?).map (·.preds)).getD [])
    (h : (enterBlock p q b
      (supportState p (exitPoint p q))).defs y) :
    (enterBlock p q b
      (abstractStates p (exitPoint p q))).defs y := by
  cases hb : p.blocks[b]? with
  | none =>
    simp only [hb, Option.map_none, Option.getD_none] at hq
    cases hq
  | some blk =>
    by_cases hy : y ∈ blk.phis
    · cases hop : p.ops[y]? with
      | none =>
        unfold enterBlock at h
        simp only [hb, hy, if_true, hop] at h
      | some op =>
        cases op with
        | phi edges =>
          cases hedge : edges[blk.preds.idxOf q]? with
          | none =>
            unfold enterBlock at h
            simp only [hb, hy, if_true, hop, hedge] at h
          | some c =>
            unfold enterBlock at h ⊢
            simp only [hb, hy, if_true, hop, hedge] at h ⊢
            exact h
        | _ =>
          unfold enterBlock at h
          simp only [hb, hy, if_true, hop] at h
    · unfold enterBlock at h ⊢
      simp only [hb, hy, if_false] at h ⊢
      exact h

/-- Supported tokens form a pre-fixpoint: every flow component's
token is supported by the component it came from. -/
theorem supportState_preFix {p : Prog} (hwf : p.wf = true) :
    PreFix p (supportState p) := by
  intro pt
  refine ⟨?_, ?_, fun _ _ _ => trivial, fun _ _ _ => trivial, ?_⟩
  · intro y t h
    rcases flow_vals_cases_refined h with h |
      ⟨b, i, x, rfl, hx, h⟩ |
      ⟨b, i, x, e, rfl, hx, hop, bb, hbb, h⟩ |
      ⟨b, rfl, (⟨q, hq, h⟩ | ⟨hclo, h⟩)⟩ |
      ⟨bb, hbb, h⟩
    · exact ValSupport.of_derived h
    · have ht : (transfer p (abstractStates p (b, i)) x).vals y t :=
        transfer_vals_subset (s := supportState p (b, i))
          (a := abstractStates p (b, i))
          (fun v u hsup => hsup.abstract)
          (fun c u hsup => hsup.abstract) h
      by_cases hres : y = x ∨ ∃ param arg,
          p.ops[x]? = some (.litCall param arg) ∧ y = param
      · rcases transfer_vals_token_origin h with
          ⟨v, hv⟩ | ⟨c, hc⟩ | rfl | rfl | rfl | rfl
        · exact Support.valSequentialVal hx hres hv ht
        · exact Support.valSequentialCell hx hres hc ht
        · exact Support.valSequentialLeaf hx hres ht (Or.inl rfl)
        · exact Support.valSequentialLeaf hx hres ht
            (Or.inr (Or.inl rfl))
        · exact Support.valSequentialLeaf hx hres ht
            (Or.inr (Or.inr (Or.inl rfl)))
        · exact Support.valSequentialLeaf hx hres ht
            (Or.inr (Or.inr (Or.inr rfl)))
      · refine Support.valSequentialSame hx ?_ ht
        have hne := transfer_vals_ne (p := p)
          (s := supportState p (b, i)) (x := x) (y := y)
          (fun hyx => hres (Or.inl hyx))
          (fun param arg hop hyparam =>
            hres (Or.inr ⟨param, arg, hop, hyparam⟩))
        rw [hne] at h
        exact h
    · exact Support.valCallFnBody hx hop hbb h
    · obtain ⟨c, hc, hrel, hphi⟩ := enterBlock_vals_support hq h
      exact Support.valEnter hq hrel hphi hc
    · obtain ⟨pt', hpt', hcomp⟩ :=
        closureEntryState_vals_cases h
      exact Support.valClosure (List.contains_iff_mem.1 hclo)
        hcomp hpt'
    · exact Support.valEscaping hbb h
  · intro c t h
    rcases flow_cells_cases_refined h with
      ⟨b, i, x, rfl, hx, h⟩ |
      ⟨b, i, x, e, rfl, hx, hop, bb, hbb, h⟩ |
      ⟨b, rfl, (⟨q, hq, h⟩ | ⟨hclo, h⟩)⟩ |
      ⟨rfl, hinit⟩ |
      ⟨bb, hbb, h⟩
    · have ht : (transfer p (abstractStates p (b, i)) x).cells c t :=
        transfer_cells_subset_of_addr_token
          (s := supportState p (b, i))
          (a := abstractStates p (b, i))
          (fun v u hsup => hsup.abstract)
          (fun c' u hsup => hsup.abstract)
          (fun v hv => hv)
          (fun a' v hop => ValSupport.store_addr hwf hop) h
      rcases transfer_cells_token_origin h with
        hc | ⟨v, hv⟩ | rfl | rfl
      · exact Support.cellSequentialCell hx hc ht
      · exact Support.cellSequentialVal hx hv ht
      · exact Support.cellSequentialLeaf hx ht (Or.inl rfl)
      · exact Support.cellSequentialLeaf hx ht (Or.inr rfl)
    · exact Support.cellCallFnBody hx hop hbb h
    · rw [enterBlock_cells_of_mem_pred hq] at h
      exact Support.cellEnter hq h
    · obtain ⟨pt', hpt', hcomp⟩ :=
        closureEntryState_cells_cases h
      exact Support.cellClosure (List.contains_iff_mem.1 hclo)
        hcomp hpt'
    · unfold initialState at hinit
      obtain ⟨hobj, rfl⟩ := hinit
      exact Support.cellInitial hobj
    · exact Support.cellEscaping hbb h
  · intro y h
    rcases flow_defs_cases_refined h with h |
      ⟨b, i, x, rfl, hx, h⟩ |
      ⟨b, i, x, e, rfl, hx, hop, bb, hbb, h⟩ |
      ⟨b, rfl, (⟨q, hq, h⟩ | ⟨hclo, h⟩)⟩ |
      ⟨bb, hbb, h⟩
    · exact abstract_defs_of_derived h
    · exact sequential_defs_le_abstractStates hx
        (transfer_defs_subset (s := supportState p (b, i))
          (a := abstractStates p (b, i)) (fun v hv => hv) h)
    · have hexits : (exitsJoin p (abstractStates p)
          (bodyBlocks p e)).defs y := by
        unfold exitsJoin
        exact (AState.le_joinList_of_mem
          ((List.mem_map
            (f := fun b => abstractStates p (exitPoint p b))).2
            ⟨bb, hbb, rfl⟩)).2.2.2.2 y h
      exact AState.le_trans (AState.le_join_right _ _)
        (callFn_le_abstractStates hx hop) |>.2.2.2.2 y hexits
    · exact (enterBlock_le_abstractStates_of_pred hq).2.2.2.2 y
        (enterBlock_defs_abstract hq h)
    · obtain ⟨pt', hpt', hcomp⟩ :=
        closureEntryState_defs_cases h
      exact (closureEntry_le_abstractStates hclo).2.2.2.2 y
        (closureEntryState_defs_of_component hcomp hpt')
    · have hesc : (escapingWrites p (abstractStates p)).defs y := by
        unfold escapingWrites exitsJoin
        exact (AState.le_joinList_of_mem
          ((List.mem_map
            (f := fun b => abstractStates p (exitPoint p b))).2
            ⟨bb, hbb, rfl⟩)).2.2.2.2 y h
      exact (escapingWrites_le_abstractStates p _).2.2.2.2 y hesc

/-- Every abstract value token has a support derivation. -/
theorem ValSupport.of_abstract {p : Prog} (hwf : p.wf = true)
    {pt : Point} {y : Nat} {t : Token}
    (h : (abstractStates p pt).vals y t) : ValSupport p pt y t :=
  (abstractStates_le_preFix (supportState_preFix hwf) pt).1 y t h

/-- Every abstract cell token has a support derivation. -/
theorem CellSupport.of_abstract {p : Prog} (hwf : p.wf = true)
    {pt : Point} {c : ACell} {t : Token}
    (h : (abstractStates p pt).cells c t) : CellSupport p pt c t :=
  (abstractStates_le_preFix (supportState_preFix hwf) pt).2.1 c t h

/-- A join of closed states is closed: a derived token of the
join is derived in one side. -/
theorem Closed.join {p : Prog} {a b : AState} (ha : Closed p a)
    (hb : Closed p b) : Closed p (a.join b) := by
  refine ⟨?_, fun c t h => h.elim, fun o q h => h.elim, ?_, ?_⟩
  · intro y t h
    change derivedVals p (a.join b) y t at h
    unfold derivedVals at h
    cases hop : p.ops[y]? with
    | none => simp [hop] at h
    | some op =>
      cases op with
      | root known =>
        simp only [hop] at h
        cases known <;> simp only [if_true, Bool.false_eq_true,
          if_false] at h
        · exact Or.inl (ha.1 y t (by
            show derivedVals p a y t
            unfold derivedVals
            simp [hop, h]))
        · exact Or.inl (ha.1 y t (by
            show derivedVals p a y t
            unfold derivedVals
            simp [hop, h]))
      | fieldAddr base k =>
        simp only [hop] at h
        rcases h with ⟨c, hc, rfl⟩ | ⟨o, ho, rfl⟩ | ⟨hu, rfl⟩ |
          ⟨hn, rfl⟩
        · rcases hc with hc | hc
          · exact Or.inl (ha.1 y _ (by
              show derivedVals p a y _
              unfold derivedVals
              simp only [hop]
              exact Or.inl ⟨c, hc, rfl⟩))
          · exact Or.inr (hb.1 y _ (by
              show derivedVals p b y _
              unfold derivedVals
              simp only [hop]
              exact Or.inl ⟨c, hc, rfl⟩))
        · rcases ho with ho | ho
          · exact Or.inl (ha.1 y _ (by
              show derivedVals p a y _
              unfold derivedVals
              simp only [hop]
              exact Or.inr (Or.inl ⟨o, ho, rfl⟩)))
          · exact Or.inr (hb.1 y _ (by
              show derivedVals p b y _
              unfold derivedVals
              simp only [hop]
              exact Or.inr (Or.inl ⟨o, ho, rfl⟩)))
        · rcases hu with hu | hu
          · exact Or.inl (ha.1 y _ (by
              show derivedVals p a y _
              unfold derivedVals
              simp only [hop]
              exact Or.inr (Or.inr (Or.inl ⟨hu, rfl⟩))))
          · exact Or.inr (hb.1 y _ (by
              show derivedVals p b y _
              unfold derivedVals
              simp only [hop]
              exact Or.inr (Or.inr (Or.inl ⟨hu, rfl⟩))))
        · rcases hn with hn | hn
          · exact Or.inl (ha.1 y _ (by
              show derivedVals p a y _
              unfold derivedVals
              simp only [hop]
              exact Or.inr (Or.inr (Or.inr ⟨hn, rfl⟩))))
          · exact Or.inr (hb.1 y _ (by
              show derivedVals p b y _
              unfold derivedVals
              simp only [hop]
              exact Or.inr (Or.inr (Or.inr ⟨hn, rfl⟩))))
      | indexAddr base ix =>
        simp only [hop] at h
        rcases h with ⟨c, hc, rfl⟩ | ⟨o, ho, rfl⟩ | ⟨hu, rfl⟩ |
          ⟨hn, rfl⟩
        · rcases hc with hc | hc
          · exact Or.inl (ha.1 y _ (by
              show derivedVals p a y _
              unfold derivedVals
              simp only [hop]
              exact Or.inl ⟨c, hc, rfl⟩))
          · exact Or.inr (hb.1 y _ (by
              show derivedVals p b y _
              unfold derivedVals
              simp only [hop]
              exact Or.inl ⟨c, hc, rfl⟩))
        · rcases ho with ho | ho
          · exact Or.inl (ha.1 y _ (by
              show derivedVals p a y _
              unfold derivedVals
              simp only [hop]
              exact Or.inr (Or.inl ⟨o, ho, rfl⟩)))
          · exact Or.inr (hb.1 y _ (by
              show derivedVals p b y _
              unfold derivedVals
              simp only [hop]
              exact Or.inr (Or.inl ⟨o, ho, rfl⟩)))
        · rcases hu with hu | hu
          · exact Or.inl (ha.1 y _ (by
              show derivedVals p a y _
              unfold derivedVals
              simp only [hop]
              exact Or.inr (Or.inr (Or.inl ⟨hu, rfl⟩))))
          · exact Or.inr (hb.1 y _ (by
              show derivedVals p b y _
              unfold derivedVals
              simp only [hop]
              exact Or.inr (Or.inr (Or.inl ⟨hu, rfl⟩))))
        · rcases hn with hn | hn
          · exact Or.inl (ha.1 y _ (by
              show derivedVals p a y _
              unfold derivedVals
              simp only [hop]
              exact Or.inr (Or.inr (Or.inr ⟨hn, rfl⟩))))
          · exact Or.inr (hb.1 y _ (by
              show derivedVals p b y _
              unfold derivedVals
              simp only [hop]
              exact Or.inr (Or.inr (Or.inr ⟨hn, rfl⟩))))
      | litParam args =>
        simp only [hop] at h
        obtain ⟨arg, harg, htok⟩ := h
        rcases htok with htok | htok
        · exact Or.inl (ha.1 y t (by
            show derivedVals p a y t
            unfold derivedVals
            simp only [hop]
            exact ⟨arg, harg, htok⟩))
        · exact Or.inr (hb.1 y t (by
            show derivedVals p b y t
            unfold derivedVals
            simp only [hop]
            exact ⟨arg, harg, htok⟩))
      | _ => simp [hop] at h
  · intro y k h
    change derivedCtx p (a.join b) y k at h
    unfold derivedCtx at h
    cases hop : p.ops[y]? with
    | none => simp [hop] at h
    | some op =>
      cases op with
      | litParam args =>
        simp only [hop] at h
        obtain ⟨arg, harg, htok⟩ := h
        rcases htok with htok | htok
        · exact Or.inl (ha.2.2.2.1 y k (by
            show derivedCtx p a y k
            unfold derivedCtx
            simp only [hop]
            exact ⟨arg, harg, htok⟩))
        · exact Or.inr (hb.2.2.2.1 y k (by
            show derivedCtx p b y k
            unfold derivedCtx
            simp only [hop]
            exact ⟨arg, harg, htok⟩))
      | _ => simp [hop] at h
  · intro y h
    change derivedDefs p (a.join b) y at h
    unfold derivedDefs at h
    cases hop : p.ops[y]? with
    | none => simp [hop] at h
    | some op =>
      cases op with
      | root known =>
        cases known with
        | true => simp [hop] at h
        | false =>
          exact Or.inl (ha.2.2.2.2 y (by
            show derivedDefs p a y
            unfold derivedDefs
            simp [hop]))
      | fieldAddr base k =>
        simp only [hop] at h
        rcases h with h | h
        · exact Or.inl (ha.2.2.2.2 y (by
            show derivedDefs p a y
            unfold derivedDefs
            simp only [hop]
            exact h))
        · exact Or.inr (hb.2.2.2.2 y (by
            show derivedDefs p b y
            unfold derivedDefs
            simp only [hop]
            exact h))
      | indexAddr base ix =>
        simp only [hop] at h
        rcases h with h | h
        · exact Or.inl (ha.2.2.2.2 y (by
            show derivedDefs p a y
            unfold derivedDefs
            simp only [hop]
            exact h))
        · exact Or.inr (hb.2.2.2.2 y (by
            show derivedDefs p b y
            unfold derivedDefs
            simp only [hop]
            exact h))
      | litParam args =>
        simp only [hop] at h
        obtain ⟨arg, harg, hdefs⟩ := h
        rcases hdefs with hdefs | hdefs
        · exact Or.inl (ha.2.2.2.2 y (by
            show derivedDefs p a y
            unfold derivedDefs
            simp only [hop]
            exact ⟨arg, harg, hdefs⟩))
        · exact Or.inr (hb.2.2.2.2 y (by
            show derivedDefs p b y
            unfold derivedDefs
            simp only [hop]
            exact ⟨arg, harg, hdefs⟩))
      | _ => simp [hop] at h

theorem Closed.bot_join {p : Prog} {b : AState} (hb : Closed p b) :
    Closed p (AState.bot.join b) := by
  have hjoin : AState.bot.join b = b := by
    cases b
    simp [AState.join, AState.bot]
  rw [hjoin]
  exact hb

theorem Closed.join_bot {p : Prog} {a : AState} (ha : Closed p a) :
    Closed p (a.join AState.bot) := by
  have hjoin : a.join AState.bot = a := by
    cases a
    simp [AState.join, AState.bot]
  rw [hjoin]
  exact ha

theorem Closed.joinList {p : Prog} {l : List AState}
    (h : ∀ s ∈ l, Closed p s) :
    l = [] ∨ Closed p (AState.joinList l) := by
  cases l with
  | nil => exact Or.inl rfl
  | cons a l =>
    right
    unfold AState.joinList
    have key : ∀ (l : List AState) (acc : AState),
        Closed p acc → (∀ s ∈ l, Closed p s) →
        Closed p (l.foldl AState.join acc) := by
      intro l
      induction l with
      | nil => intro acc hacc _; exact hacc
      | cons a l ih =>
        intro acc hacc hl
        simp only [List.foldl_cons]
        exact ih _ (Closed.join hacc (hl a (by simp)))
          (fun s hs => hl s (List.mem_cons_of_mem a hs))
    simp only [List.foldl_cons]
    exact key l _ (Closed.bot_join (h a (by simp)))
      (fun s hs => h s (List.mem_cons_of_mem a hs))

theorem Closed.join_abstract_exitsJoin {p : Prog} {pt : Point}
    {bs : List Nat} :
    Closed p ((abstractStates p pt).join
      (exitsJoin p (abstractStates p) bs)) := by
  have hexits : bs = [] ∨
      Closed p (exitsJoin p (abstractStates p) bs) := by
    unfold exitsJoin
    rcases Closed.joinList (l := bs.map fun b =>
        abstractStates p (exitPoint p b)) (by
        intro s hs
        obtain ⟨b, -, rfl⟩ := List.mem_map.mp hs
        exact closed_abstractStates p _) with h | h
    · left
      cases bs with
      | nil => rfl
      | cons b bs => simp at h
    · exact Or.inr h
  rcases hexits with rfl | h
  · show Closed p ((abstractStates p pt).join
      (exitsJoin p (abstractStates p) []))
    have hbot : exitsJoin p (abstractStates p) [] = AState.bot := rfl
    rw [hbot]
    exact Closed.join_bot (closed_abstractStates p pt)
  · exact Closed.join (closed_abstractStates p pt) h

/-- A supported token is reachable in a closed state, where a
root token's root is defined there, a site token's site is
defined and holds it there, and a selection's base is defined
and holds the token selected from there: the three leaves a
derivation cannot carry across points by itself. -/
theorem Support.holderReachTok {p : Prog} {a : AState} {T : AVal}
    {t : Token} (hclosed : Closed p a)
    (hroot : ∀ r known path,
      t = .addr ⟨rootObj r known, path⟩ → a.defs r)
    (hsite : ∀ x, t = .obj (.site x) ∨
      t = .addr ⟨.site x, []⟩ → a.defs x ∧ a.vals x t)
    (hfield : ∀ (x base k : Nat) (t₀ : Token),
      p.ops[x]? = some (Op.fieldAddr base k) →
      selTokens (fun u => u = t₀) (.fld k) t →
      a.defs base ∧ a.vals base t₀)
    (hindex : ∀ (x base : Nat) (ix : Ix) (t₀ : Token),
      p.ops[x]? = some (Op.indexAddr base ix) →
      selTokens (fun u => u = t₀) (.elem ix) t →
      a.defs base ∧ a.vals base t₀)
    {pt : Point} {s : (Nat × Token) ⊕ (ACell × Token)}
    (h : Support p pt s) :
    match s with
    | .inl (_, t') => t' = t → HolderReachTok p a T t
    | .inr (_, t') => t' = t → HolderReachTok p a T t := by
  induction h with
  | valDerivedRoot hop =>
    intro ht
    rename_i pt x known
    subst ht
    refine Or.inl (ReachTok.val (v := x) ?_ ?_)
    · apply hroot x known []
      cases known <;> rfl
    · apply hclosed.1
      show derivedVals p a x _
      cases known <;> simp [derivedVals, hop]
  | valDerivedField hop hsel _ _ =>
    intro ht
    subst ht
    obtain ⟨hdefs, hvals⟩ := hfield _ _ _ _ hop hsel
    obtain ⟨x, hx⟩ : ∃ x, p.ops[x]? = some (Op.fieldAddr _ _) :=
      ⟨_, hop⟩
    refine Or.inl (ReachTok.val (v := x) ?_ ?_)
    · apply hclosed.2.2.2.2
      show derivedDefs p a _
      unfold derivedDefs
      simp only [hx]
      exact hdefs
    · apply hclosed.1
      show derivedVals p a _ _
      unfold derivedVals
      simp only [hx]
      exact selTokens_mono (fun u hu => hu.symm ▸ hvals) _ _ hsel
  | valDerivedIndex hop hsel _ _ =>
    intro ht
    subst ht
    obtain ⟨hdefs, hvals⟩ := hindex _ _ _ _ hop hsel
    obtain ⟨x, hx⟩ : ∃ x, p.ops[x]? = some (Op.indexAddr _ _) :=
      ⟨_, hop⟩
    refine Or.inl (ReachTok.val (v := x) ?_ ?_)
    · apply hclosed.2.2.2.2
      show derivedDefs p a _
      unfold derivedDefs
      simp only [hx]
      exact hdefs
    · apply hclosed.1
      show derivedVals p a _ _
      unfold derivedVals
      simp only [hx]
      exact selTokens_mono (fun u hu => hu.symm ▸ hvals) _ _ hsel
  | valDerivedLitParam _ _ _ ih =>
    exact ih
  | valSequentialVal _ _ _ _ ih =>
    exact ih
  | valSequentialCell _ _ _ _ ih =>
    exact ih
  | valSequentialLeaf _ _ _ hleaf =>
    intro ht
    subst ht
    rcases hleaf with rfl | rfl | hsite' | hsite'
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · obtain ⟨hdefs, hvals⟩ := hsite _ (Or.inl hsite')
      exact Or.inl (ReachTok.val hdefs hvals)
    · obtain ⟨hdefs, hvals⟩ := hsite _ (Or.inr hsite')
      exact Or.inl (ReachTok.val hdefs hvals)
  | valSequentialSame _ _ _ ih =>
    exact ih
  | valCallFnBody _ _ _ _ ih =>
    exact ih
  | valEnter _ _ _ _ ih =>
    exact ih
  | valClosure _ _ _ ih =>
    exact ih
  | valEscaping _ _ ih =>
    exact ih
  | cellInitial _ =>
    intro ht
    subst ht
    exact Or.inr (Or.inl rfl)
  | cellSequentialCell _ _ _ ih =>
    exact ih
  | cellSequentialVal _ _ _ ih =>
    exact ih
  | cellSequentialLeaf _ _ hleaf =>
    intro ht
    subst ht
    rcases hleaf with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  | cellCallFnBody _ _ _ _ ih =>
    exact ih
  | cellEnter _ _ ih =>
    exact ih
  | cellClosure _ _ _ ih =>
    exact ih
  | cellEscaping _ _ ih =>
    exact ih


/-! ## Persistence of a caller's value through a closure body

A value the caller defines, that no instruction or Phi of the body
defines and that is not an address naming a place, holds at the
body's entry every token it holds at a point of the body, and at
the point after a call of the body: the body's transfers do not
replace it, an edge into a block of the body carries it from the
predecessor in the body, and the tokens the flow joins into the
body — the entry component and the escaping writes — are already
at the entry. This is what a frame holder's tokens are reachable
by: the frame's value is defined in the caller, and its tokens at
the return point are in the entry state, hence in every state the
body is read in. -/

theorem bodyBlocks_clo {p : Prog} {e b : Nat}
    (hb : b ∈ bodyBlocks p e) : p.cloOf b = true := by
  unfold bodyBlocks at hb
  exact (List.mem_filter.1 hb).2

theorem closureEntries_clo {p : Prog} (hwf : p.wf = true)
    {e : Nat} (he : e ∈ closureEntries p) : p.cloOf e = true := by
  unfold closureEntries at he
  obtain ⟨op, hop, heq⟩ := List.mem_filterMap.1 he
  have hwfClo : p.wfClo = true := by
    unfold Prog.wf at hwf
    simp only [Bool.and_eq_true] at hwf
    exact hwf.1.2
  unfold Prog.wfClo at hwfClo
  simp only [Bool.and_eq_true, List.all_eq_true] at hwfClo
  have h := hwfClo.1.1.1.1 op hop
  have key : ∀ e' : Nat, op = .mkClosure e' ∨ op = .callFn e' ∨
      op = .deferFn e' → e' = e → p.cloOf e = true := by
    intro e' hop' rfl
    rcases hop' with rfl | rfl | rfl <;>
      simp only [] at h <;>
      (unfold Prog.cloOf
       cases hb : p.blocks[e']? with
       | none => simp [hb] at h
       | some blk =>
         simp only [hb, Option.any_some, Bool.and_eq_true] at h ⊢
         exact h.1)
  cases op with
  | mkClosure e' =>
    exact key e' (Or.inl rfl) (by simpa using heq)
  | callFn e' =>
    exact key e' (Or.inr (Or.inl rfl)) (by simpa using heq)
  | deferFn e' =>
    exact key e' (Or.inr (Or.inr rfl)) (by simpa using heq)
  | _ => simp at heq

theorem entry_mem_bodyBlocks {p : Prog} (hwf : p.wf = true)
    {e : Nat} (he : e ∈ closureEntries p) :
    e ∈ bodyBlocks p e := by
  unfold bodyBlocks Prog.blocksAfter
  refine List.mem_filter.2 ⟨?_, closureEntries_clo hwf he⟩
  exact mem_closeIter_of_mem _ _ (by simp)

/-- An id whose tokens persist through the body of `e`: no
instruction or Phi of the body defines it, it is not an address
naming a place, and a func literal's parameter's arguments persist
too. -/
inductive BodyQual (p : Prog) (e : Nat) : Nat → Prop where
  | base {y : Nat}
      (hnot : ∀ b ∈ bodyBlocks p e,
        y ∉ instrsOf p b ∧ y ∉ phisOf p b)
      (hfield : ∀ base k, p.ops[y]? ≠ some (.fieldAddr base k))
      (hindex : ∀ base ix, p.ops[y]? ≠ some (.indexAddr base ix))
      (hlit : ∀ args, p.ops[y]? ≠ some (Op.litParam args)) :
      BodyQual p e y
  | litParam {y : Nat} {args : List Nat}
      (hop : p.ops[y]? = some (Op.litParam args))
      (hargs : ∀ a ∈ args, BodyQual p e a)
      (hnot : ∀ b ∈ bodyBlocks p e,
        y ∉ instrsOf p b ∧ y ∉ phisOf p b) :
      BodyQual p e y

theorem BodyQual.not_body {p : Prog} {e y : Nat}
    (h : BodyQual p e y) : ∀ b ∈ bodyBlocks p e,
      y ∉ instrsOf p b ∧ y ∉ phisOf p b := by
  cases h with
  | base hnot _ _ _ => exact hnot
  | litParam _ _ hnot => exact hnot

theorem BodyQual.not_field {p : Prog} {e y : Nat}
    (h : BodyQual p e y) :
    ∀ base k, p.ops[y]? ≠ some (.fieldAddr base k) := by
  cases h with
  | base _ hfield _ _ => exact hfield
  | litParam hop _ _ =>
    intro base k hcon
    rw [hop] at hcon
    cases hcon

theorem BodyQual.not_index {p : Prog} {e y : Nat}
    (h : BodyQual p e y) :
    ∀ base ix, p.ops[y]? ≠ some (.indexAddr base ix) := by
  cases h with
  | base _ _ hindex _ => exact hindex
  | litParam hop _ _ =>
    intro base ix hcon
    rw [hop] at hcon
    cases hcon

/-- A supported token of a persisting id at a point of the body is
in the entry state. -/
theorem Support.body_vals_entry {p : Prog} (hwf : p.wf = true)
    (hshape : Shape p) {e : Nat} (he : e ∈ closureEntries p)
    {pt : Point} {s : (Nat × Token) ⊕ (ACell × Token)}
    (h : Support p pt s) :
    match s with
    | .inl (y, t) => pt.1 ∈ bodyBlocks p e → BodyQual p e y →
        (abstractStates p (e, 0)).vals y t
    | .inr _ => True := by
  induction h with
  | valDerivedRoot hop =>
    rename_i _pt x known
    intro _ _
    apply (closed_abstractStates p _).1
    show derivedVals p (abstractStates p (e, 0)) x _
    cases known <;> simp [derivedVals, hop]
  | valDerivedField hop hsel hsup ih =>
    rename_i _pt _x _base _k _t0 _t
    intro _ hqual
    exact absurd hop (hqual.not_field _ _)
  | valDerivedIndex hop hsel hsup ih =>
    rename_i _pt _x _base _ix _t0 _t
    intro _ hqual
    exact absurd hop (hqual.not_index _ _)
  | valDerivedLitParam hop ha hsup ih =>
    rename_i _pt x a args t
    intro hpt hqual
    cases hqual with
    | base _ _ _ hlit => exact absurd hop (hlit args)
    | litParam hop' hargs _ =>
      rw [hop] at hop'
      cases hop'
      apply (closed_abstractStates p _).1
      show derivedVals p (abstractStates p (e, 0)) x t
      unfold derivedVals
      simp only [hop]
      exact ⟨a, ha, ih hpt (hargs a ha)⟩
  | valSequentialVal hx hres hsup ht ih =>
    rename_i b i x y _v _t
    intro hpt hqual
    have hb : b ∈ bodyBlocks p e := hpt
    rcases hres with rfl | ⟨param, arg, hop, rfl⟩
    · exact absurd (List.mem_of_getElem? hx)
        (hqual.not_body b hb).1
    · have hclo := bodyBlocks_clo hb
      exact absurd hop
        ((hshape.2.2.2.2.2.2.1 b x hclo
          (List.mem_of_getElem? hx)).1 y arg)
  | valSequentialCell hx hres hsup ht ih =>
    rename_i b i x y _c _t
    intro hpt hqual
    have hb : b ∈ bodyBlocks p e := hpt
    rcases hres with rfl | ⟨param, arg, hop, rfl⟩
    · exact absurd (List.mem_of_getElem? hx)
        (hqual.not_body b hb).1
    · have hclo := bodyBlocks_clo hb
      exact absurd hop
        ((hshape.2.2.2.2.2.2.1 b x hclo
          (List.mem_of_getElem? hx)).1 y arg)
  | valSequentialLeaf hx hres ht hleaf =>
    rename_i b i x y _t
    intro hpt hqual
    have hb : b ∈ bodyBlocks p e := hpt
    rcases hres with rfl | ⟨param, arg, hop, rfl⟩
    · exact absurd (List.mem_of_getElem? hx)
        (hqual.not_body b hb).1
    · have hclo := bodyBlocks_clo hb
      exact absurd hop
        ((hshape.2.2.2.2.2.2.1 b x hclo
          (List.mem_of_getElem? hx)).1 y arg)
  | valSequentialSame hx hsup ht ih =>
    intro hpt hqual
    exact ih hpt hqual
  | valCallFnBody hx hop hbb hsup ih =>
    rename_i b i x e' _bb _y _t
    intro hpt _
    have hb : b ∈ bodyBlocks p e := hpt
    have hclo := bodyBlocks_clo hb
    have hfunc := hshape.2.2.2.1 b x e' (List.mem_of_getElem? hx)
      (Or.inr (Or.inl hop))
    rw [hclo] at hfunc
    cases hfunc
  | valEnter hq hrel hphi hsup ih =>
    rename_i q b y c _t
    intro hpt hqual
    have hb : b ∈ bodyBlocks p e := hpt
    rcases hphi with hphi | rfl
    · exact absurd hphi (hqual.not_body b hb).2
    · apply ih _ hqual
      -- The predecessor is in the same body.
      have hregion : regionSame p q b := by
        cases hblk : p.blocks[b]? with
        | none =>
          simp only [hblk, Option.map_none, Option.getD_none] at hq
          cases hq
        | some blk =>
          refine hshape.2.2.2.2.2.2.2.2.2.2.2.1 b blk q hblk ?_
          simpa only [hblk, Option.map_some, Option.getD_some] using hq
      rcases hregion with ⟨-, hclo⟩ | ⟨e', he', hqbody, hbbody⟩
      · rw [bodyBlocks_clo hb] at hclo
        cases hclo
      · have hee : e' = e :=
          hshape.2.2.2.2.2.2.2.2.2.2.1 b e' e he' he hbbody hb
        subst hee
        exact hqbody
  | valClosure he' hcomp hsup ih =>
    rename_i e' y _pt t
    intro hpt _
    have hee : e = e' :=
      hshape.2.2.2.2.2.2.2.2.2.2.1 e' e e' he he' hpt
        (entry_mem_bodyBlocks hwf he')
    subst hee
    exact (closureEntry_le_abstractStates
      (List.contains_iff_mem.2 he)).1 y t
      (closureEntryState_vals_of_component hcomp hsup.abstract)
  | valEscaping hbb hsup ih =>
    rename_i _pt bb y t
    intro _ _
    have hexits : (exitsJoin p (abstractStates p)
        (((closureEntries p).filter (p.escaping ·)).flatMap
          (bodyBlocks p))).vals y t := by
      unfold exitsJoin
      exact (AState.le_joinList_of_mem
        (List.mem_map.mpr ⟨bb, hbb, rfl⟩)).1 y t hsup.abstract
    exact (escapingWrites_le_abstractStates p (e, 0)).1 y t hexits
  | cellInitial _ => trivial
  | cellSequentialCell _ _ _ _ => trivial
  | cellSequentialVal _ _ _ _ => trivial
  | cellSequentialLeaf _ _ _ => trivial
  | cellCallFnBody _ _ _ _ _ => trivial
  | cellEnter _ _ _ => trivial
  | cellClosure _ _ _ _ => trivial
  | cellEscaping _ _ _ => trivial

theorem BodyQual.body_vals_entry {p : Prog} (hwf : p.wf = true)
    (hshape : Shape p) {e : Nat} (he : e ∈ closureEntries p)
    {b i y : Nat} {t : Token} (hb : b ∈ bodyBlocks p e)
    (hqual : BodyQual p e y)
    (h : (abstractStates p (b, i)).vals y t) :
    (abstractStates p (e, 0)).vals y t :=
  (ValSupport.of_abstract hwf h).body_vals_entry hwf hshape he hb
    hqual

theorem mem_pointsOf_callFn {p : Prog} {b i x e : Nat}
    (hx : (instrsOf p b)[i]? = some x)
    (hop : p.ops[x]? = some (.callFn e)) :
    (b, i) ∈ pointsOf p (fun op => op == .callFn e) := by
  unfold pointsOf
  refine List.mem_filter.2 ⟨?_, ?_⟩
  · refine mem_allPoints ?_ ?_
    · unfold instrsOf at hx
      cases hb : p.blocks[b]? with
      | none => simp [hb] at hx
      | some blk => exact (List.getElem?_eq_some_iff.1 hb).1
    · obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.1 hx
      omega
  · simp [hx, hop]

/-- The transfer of a call keeps the call point's tokens of an id,
which the body's entry joins. -/
theorem call_transfer_vals_entry {p : Prog} {e b i x y : Nat}
    {t : Token} (he : e ∈ closureEntries p)
    (hx : (instrsOf p b)[i]? = some x)
    (hop : p.ops[x]? = some (.callFn e))
    (ht : (transfer p (abstractStates p (b, i)) x).vals y t) :
    (abstractStates p (e, 0)).vals y t := by
  have hcall : (abstractStates p (b, i)).vals y t := by
    unfold transfer at ht
    simp only [hop] at ht
    exact ht
  exact (closureEntry_le_abstractStates
    (List.contains_iff_mem.2 he)).1 y t
    ((AState.le_trans
      (AState.le_joinList_of_mem
        (List.mem_map.mpr ⟨(b, i), mem_pointsOf_callFn hx hop, rfl⟩))
      (called_le_closureEntryState p (abstractStates p) e)).1
      y t hcall)

/-- A supported token of a persisting id at the point after a call
of the body is in the entry state: the transfer of the call keeps
the call point's tokens, which the entry joins, and the body's
exits carry the entry's. -/
theorem Support.return_vals_entry {p : Prog} (hwf : p.wf = true)
    (hshape : Shape p) {e : Nat} (he : e ∈ closureEntries p)
    {pt : Point} {s : (Nat × Token) ⊕ (ACell × Token)}
    (hsup : Support p pt s) :
    ∀ {b i x y : Nat} {t : Token}, pt = (b, i + 1) →
      s = .inl (y, t) → BodyQual p e y →
      (∀ args a, p.ops[y]? = some (Op.litParam args) →
        a ∈ args → ∀ (b i x : Nat) (t : Token),
          (instrsOf p b)[i]? = some x →
          p.ops[x]? = some (.callFn e) →
          (abstractStates p (b, i + 1)).vals a t →
          (abstractStates p (e, 0)).vals a t) →
      (instrsOf p b)[i]? = some x →
      p.ops[x]? = some (.callFn e) →
      (abstractStates p (e, 0)).vals y t := by
  induction hsup with
  | valDerivedRoot hop =>
    rename_i _pt x known
    intro b i x' y t _ hs hqual _ _ _
    cases hs
    apply (closed_abstractStates p _).1
    show derivedVals p (abstractStates p (e, 0)) x _
    cases known <;> simp [derivedVals, hop]
  | valDerivedField hop hsel hsup ih =>
    rename_i _pt x _base _k _t0 _t
    intro b i x' y t _ hs hqual _ _ _
    cases hs
    exact absurd hop (hqual.not_field _ _)
  | valDerivedIndex hop hsel hsup ih =>
    rename_i _pt x _base _ix _t0 _t
    intro b i x' y t _ hs hqual _ _ _
    cases hs
    exact absurd hop (hqual.not_index _ _)
  | valDerivedLitParam hop ha hsup' ih =>
    rename_i _pt x a args t
    intro b i x' y t' hpt hs hqual hlit hx hopcall
    subst hpt
    cases hs
    have harg : (abstractStates p (e, 0)).vals a t :=
      hlit args a hop ha b i x' t hx hopcall
        (ValSupport.abstract hsup')
    apply (closed_abstractStates p _).1
    show derivedVals p (abstractStates p (e, 0)) x t
    unfold derivedVals
    simp only [hop]
    exact ⟨a, ha, harg⟩
  | valSequentialVal hx' hres hsup ht ih =>
    rename_i b' i' x' y' _v t
    intro b i x y t' hpt hs _ _ hx hop
    cases hs
    injection hpt with hb hi
    subst hb
    have hii : i' = i := by omega
    subst hii
    have hxx : x' = x := by
      rw [hx] at hx'
      cases hx'
      rfl
    subst hxx
    exact call_transfer_vals_entry he hx hop ht
  | valSequentialCell hx' hres hsup ht ih =>
    rename_i b' i' x' y' _c t
    intro b i x y t' hpt hs _ _ hx hop
    cases hs
    injection hpt with hb hi
    subst hb
    have hii : i' = i := by omega
    subst hii
    have hxx : x' = x := by
      rw [hx] at hx'
      cases hx'
      rfl
    subst hxx
    exact call_transfer_vals_entry he hx hop ht
  | valSequentialLeaf hx' hres ht hleaf =>
    rename_i b' i' x' y' t
    intro b i x y t' hpt hs _ _ hx hop
    cases hs
    injection hpt with hb hi
    subst hb
    have hii : i' = i := by omega
    subst hii
    have hxx : x' = x := by
      rw [hx] at hx'
      cases hx'
      rfl
    subst hxx
    exact call_transfer_vals_entry he hx hop ht
  | valSequentialSame hx' hsup ht ih =>
    rename_i b' i' x' y' t
    intro b i x y t' hpt hs _ _ hx hop
    cases hs
    injection hpt with hb hi
    subst hb
    have hii : i' = i := by omega
    subst hii
    have hxx : x' = x := by
      rw [hx] at hx'
      cases hx'
      rfl
    subst hxx
    exact call_transfer_vals_entry he hx hop ht
  | valCallFnBody hx' hop' hbb hsup' ih =>
    rename_i b' i' x' e' bb y' t
    intro b i x y t' hpt hs hqual _ hx hop
    cases hs
    injection hpt with hb hi
    subst hb
    have hii : i' = i := by omega
    subst hii
    have hxx : x' = x := by
      rw [hx] at hx'
      cases hx'
      rfl
    subst hxx
    rw [hop] at hop'
    cases hop'
    exact hsup'.body_vals_entry hwf hshape he hbb hqual
  | valEnter hq hrel _hphi hsup ih =>
    rename_i _q b' _y _c _t
    intro b i x y t hpt _ _ _ _ _
    injection hpt with _ hi
    omega
  | valClosure he hcomp hsup ih =>
    rename_i _e' _y _pt _t
    intro b i x y t hpt _ _ _ _ _
    injection hpt with _ hi
    omega
  | valEscaping hbb hsup' ih =>
    rename_i _pt bb y' t
    intro b i x y t' _ hs _ _ _ _
    cases hs
    have hexits : (exitsJoin p (abstractStates p)
        (((closureEntries p).filter (p.escaping ·)).flatMap
          (bodyBlocks p))).vals y' t := by
      unfold exitsJoin
      exact (AState.le_joinList_of_mem
        (List.mem_map.mpr ⟨bb, hbb, rfl⟩)).1 y' t hsup'.abstract
    exact (escapingWrites_le_abstractStates p (e, 0)).1 y' t hexits
  | cellInitial hobj =>
    rename_i _c
    intro b i x y t _ hs _ _ _ _
    cases hs
  | cellSequentialCell hx hsup ht ih =>
    rename_i _b _i _x _c _c0 _t
    intro b i x y t _ hs _ _ _ _
    cases hs
  | cellSequentialVal hx hsup ht ih =>
    rename_i _b _i _x _v _c _t
    intro b i x y t _ hs _ _ _ _
    cases hs
  | cellSequentialLeaf hx ht hleaf =>
    rename_i _b _i _x _c _t
    intro b i x y t _ hs _ _ _ _
    cases hs
  | cellCallFnBody hx hop hbb hsup ih =>
    rename_i _b _i _x _e _bb _c _t
    intro b i x y t _ hs _ _ _ _
    cases hs
  | cellEnter hq hsup ih =>
    rename_i _q _b _c _t
    intro b i x y t _ hs _ _ _ _
    cases hs
  | cellClosure he hcomp hsup ih =>
    rename_i _e _c _pt _t
    intro b i x y t _ hs _ _ _ _
    cases hs
  | cellEscaping hbb hsup ih =>
    rename_i _pt _bb _c _t
    intro b i x y t _ hs _ _ _ _
    cases hs

theorem BodyQual.return_vals_entry {p : Prog} (hwf : p.wf = true)
    (hshape : Shape p) {e y : Nat} (he : e ∈ closureEntries p)
    (hqual : BodyQual p e y) :
    ∀ (b i x : Nat) (t : Token),
      (instrsOf p b)[i]? = some x →
      p.ops[x]? = some (.callFn e) →
      (abstractStates p (b, i + 1)).vals y t →
      (abstractStates p (e, 0)).vals y t := by
  induction hqual with
  | base hnot hfield hindex hlit =>
    intro b i x t hx hop h
    refine (ValSupport.of_abstract hwf h).return_vals_entry hwf
      hshape he rfl rfl (BodyQual.base hnot hfield hindex hlit) ?_
      hx hop
    intro args a hop' _ _ _ _ _ _ _ _
    exact absurd hop' (hlit args)
  | litParam hop' hargs hnot ih =>
    intro b i x t hx hop h
    refine (ValSupport.of_abstract hwf h).return_vals_entry hwf
      hshape he rfl rfl (BodyQual.litParam hop' hargs hnot) ?_
      hx hop
    intro args a hop'' ha b' i' x' t' hx' hop''' h'
    rw [hop'] at hop''
    cases hop''
    exact ih a ha b' i' x' t' hx' hop''' h'


/-- Every token of a holder is reachable in the state the holder is
read in, given the fields of the invariant that say so: an
environment holder by its own definedness, a cell holder by the
root whose address covers its cell, a frame holder by persistence,
and a deferred or snapshot root by its root token. No silence
condition is needed. -/
theorem holderReachTok_of_fields {p : Prog} (hwf : p.wf = true)
    {R : Nat → AObj → Prop} {s : CState} {a : AState}
    (hclosed : Closed p a)
    (halphaDefs : ∀ v, s.defs v → a.defs v)
    (hsnapShape : ∀ m e, p.ops[m]? = some (Op.mkClosure e) →
      s.defs m → ∃ env defs, s.env m = .closure e env defs ∧
        ∀ v, defs v → capturedBy p e v = true ∧ s.defs v ∧
          ∃ known inst, p.ops[v]? = some (.root known) ∧
            env v = .addr inst [] ∧ R inst (rootObj v known))
    (hdeferShape : ∀ d ∈ s.defers, ∃ m : Nat,
      p.ops[m]? = some (Op.mkClosure d.1) ∧
      (∃ b i x : Nat, (instrsOf p b)[i]? = some x ∧
        p.ops[x]? = some (Op.deferFn d.1)) ∧
      ∀ v, d.2.2 v → capturedBy p d.1 v = true ∧
        ∃ known inst, p.ops[v]? = some (.root known) ∧
          d.2.1 v = .addr inst [] ∧ R inst (rootObj v known))
    (hframePersist : ∀ f ∈ s.frames, ∀ v, f.defs v →
      a.defs v ∧ ∀ t, (abstractStates p (f.blk, f.idx)).vals v t →
        a.vals v t)
    (hrootHolderDefs : ∀ r known, p.ops[r]? = some (.root known) →
      (∃ inst, (s.defs r ∧ s.env r = .addr inst []) ∨
        (∃ f ∈ s.frames, f.defs r ∧ f.env r = .addr inst []) ∨
        (∃ d ∈ s.defers, d.2.2 r ∧ d.2.1 r = .addr inst []) ∨
        (∃ m e env defs, s.defs m ∧
          p.ops[m]? = some (Op.mkClosure e) ∧
          s.env m = .closure e env defs ∧ defs r ∧
          env r = .addr inst [])) →
      a.defs r)
    {w : CVal} {T : AVal} (hholder : Holder p R s a w T)
    {t : Token} (ht : T t) : HolderReachTok p a T t := by
  cases hholder with
  | env hdefs hop =>
    rename_i v
    exact Or.inl (ReachTok.val (halphaDefs v hdefs) ht)
  | cell hR hpath hcell hload =>
    rename_i cc inst path
    obtain ⟨r, known, hr, hdefs, henv, -, hobj⟩ := hload
    refine Or.inr (Or.inr (Or.inr ⟨cc, fun u hu => hu,
      ⟨rootObj r known, []⟩, ?_, ?_⟩))
    · exact root_addr_reach hclosed hr
        (hrootHolderDefs r known hr
          ⟨inst, Or.inl ⟨hdefs, henv⟩⟩)
    · cases cc with
      | mk obj path' =>
        simp only [] at hobj
        subst hobj
        exact cellCover_root_self
  | frame hf hdefs hop =>
    rename_i f v
    obtain ⟨hdefs', hvals⟩ := hframePersist f hf v hdefs
    exact Or.inl (ReachTok.val hdefs' (hvals t ht))
  | defer hd hdefs hr =>
    rename_i d v known
    have ht' : t = .addr ⟨rootObj v known, []⟩ :=
      vals_root_abstractStates hwf hr ht
    subst ht'
    obtain ⟨m, -, -, hshape⟩ := hdeferShape d hd
    obtain ⟨-, known', inst, hr', henv, -⟩ := hshape v hdefs
    rw [hr] at hr'
    cases hr'
    refine Or.inl (ReachTok.val (v := v) ?_ ?_)
    · exact hrootHolderDefs v known hr
        ⟨inst, Or.inr (Or.inr (Or.inl ⟨d, hd, hdefs, henv⟩))⟩
    · apply hclosed.1
      show derivedVals p a v _
      unfold derivedVals rootObj
      cases known <;> simp [hr]
  | snap hdefs hm henv hdefs' hr =>
    rename_i m e v env defs known
    have ht' : t = .addr ⟨rootObj v known, []⟩ :=
      vals_root_abstractStates hwf hr ht
    subst ht'
    obtain ⟨env', defs', henv', hshape⟩ := hsnapShape m e hm hdefs
    rw [henv] at henv'
    cases henv'
    obtain ⟨-, -, known', inst, hr', henvv, -⟩ := hshape v hdefs'
    rw [hr] at hr'
    cases hr'
    refine Or.inl (ReachTok.val (v := v) ?_ ?_)
    · exact hrootHolderDefs v known hr
        ⟨inst, Or.inr (Or.inr (Or.inr
          ⟨m, e, env, defs, hdefs, hm, henv, hdefs', henvv⟩))⟩
    · apply hclosed.1
      show derivedVals p a v _
      unfold derivedVals rootObj
      cases known <;> simp [hr]


/-! ## Preservation helpers -/

theorem operandOK_of_mem_instr {p : Prog} (hshape : Shape p)
    {b x : Nat} (hb : b < p.blocks.length)
    (hx : x ∈ instrsOf p b) : operandOK p b x :=
  Or.inr ⟨b, regionSame_refl hshape hb, Or.inl hx⟩

theorem operandOK_of_mem_phi {p : Prog} (hshape : Shape p)
    {b x : Nat} (hb : b < p.blocks.length)
    (hx : x ∈ phisOf p b) : operandOK p b x :=
  Or.inr ⟨b, regionSame_refl hshape hb, Or.inr hx⟩

theorem operandOK_derived {p : Prog} {b y : Nat}
    (h : isDerivedOp p y) : operandOK p b y :=
  Or.inl h

/-- A token of the invariant state has the kind its id's operation
gives it, at the point or at a closure exit the return joined. -/
theorem Inv.vals_kind {p : Prog} {s : CState} (h : Inv p s)
    (hwf : p.wf = true) {v : Nat} {t : Token} (ht : h.a.vals v t) :
    TokenKind p v t := by
  rcases h.a_le with hle | ⟨-, -, -, -, hle⟩
  · exact vals_kind_abstractStates hwf (hle.1 v t ht)
  · rcases hle.1 v t ht with ht' | ht'
    · exact vals_kind_abstractStates hwf ht'
    · obtain ⟨b, hb, ht''⟩ := exitsJoin_vals_mem ht'
      exact vals_kind_abstractStates hwf ht''

/-- A defined root holds the address of its instance. -/
theorem Inv.root_addr {p : Prog} {s : CState} (h : Inv p s)
    (hwf : p.wf = true) {r : Nat} {known : Bool}
    (hr : p.ops[r]? = some (.root known)) (hdefs : s.defs r) :
    ∃ inst, s.env r = .addr inst [] ∧ h.R inst (rootObj r known) := by
  obtain ⟨t, ht, ha⟩ := h.alpha.1 r hdefs
  have hk := h.vals_kind hwf ha
  unfold TokenKind at hk
  simp only [hr] at hk
  subst hk
  cases henv : s.env r with
  | addr inst path =>
    unfold ValToken at ht
    rw [henv] at ht
    obtain ⟨hR, hpath⟩ := ht
    simp only [PathCorr] at hpath
    obtain ⟨rfl, -⟩ := hpath
    exact ⟨inst, by simp [henv], hR⟩
  | nil => unfold ValToken at ht; rw [henv] at ht; cases ht
  | obj o => unfold ValToken at ht; rw [henv] at ht; cases ht
  | ctx fresh => unfold ValToken at ht; rw [henv] at ht; cases ht
  | closure e env defs =>
    unfold ValToken at ht; rw [henv] at ht; cases ht

/-- A defined value's token in the invariant state. -/
theorem Inv.env_token {p : Prog} {s : CState} (h : Inv p s)
    {v : Nat} (hdefs : s.defs v) :
    ∃ t, ValToken p h.R s.iv (s.env v) t ∧ h.a.vals v t :=
  h.alpha.1 v hdefs

theorem exitsJoin_prov_mem {p : Prog} {X : Point → AState}
    {bs : List Nat} {o : AObj} {q : Provenance}
    (h : (exitsJoin p X bs).prov o q) :
    ∃ b ∈ bs, (X (b, (instrsOf p b).length)).prov o q := by
  unfold exitsJoin at h
  obtain ⟨st, hst, hq⟩ := joinList_prov_mem h
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hst
  exact ⟨b, hb, hq⟩

/-- The invariant state's provenance is below the point's, or below
the join a deferred return made. -/
theorem Inv.prov_le_point {p : Prog} {s : CState} (h : Inv p s)
    {o : AObj} {q : Provenance} (hq : h.a.prov o q) :
    (abstractStates p (s.blk, s.idx)).prov o q ∨
    ∃ b ∈ (closureEntries p).flatMap (bodyBlocks p),
      (abstractStates p (b, (instrsOf p b).length)).prov o q := by
  rcases h.a_le with hle | ⟨-, -, -, -, hle⟩
  · exact Or.inl (hle.2.2.1 o q hq)
  · rcases hle.2.2.1 o q hq with hq' | hq'
    · exact Or.inl hq'
    · obtain ⟨b, hb, hq''⟩ := exitsJoin_prov_mem hq'
      exact Or.inr ⟨b, hb, hq''⟩


theorem wf_instr_op {p : Prog} (hwf : p.wf = true) {b x : Nat}
    (hx : x ∈ instrsOf p b) :
    ∃ op, p.ops[x]? = some op ∧
      (∀ edges, op ≠ .phi edges) ∧
      (∀ args, op ≠ Op.litParam args) ∧
      (∀ base k, op ≠ .fieldAddr base k) ∧
      (∀ base ix, op ≠ .indexAddr base ix) ∧
      op ≠ .root false := by
  have hc := Prog.wf_core hwf
  unfold Prog.wfCore at hc
  simp only [Bool.and_eq_true] at hc
  unfold instrsOf at hx
  cases hb : p.blocks[b]? with
  | none => simp [hb] at hx
  | some blk =>
    simp only [hb, Option.map_some, Option.getD_some] at hx
    have hblk := (List.all_eq_true.1 hc.1.2) blk
      (List.mem_of_getElem? hb)
    simp only [Bool.and_eq_true] at hblk
    have hx' := (List.all_eq_true.1 hblk.2) x hx
    cases hop : p.ops[x]? with
    | none => simp [hop] at hx'
    | some op =>
      refine ⟨op, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · intro edges h; cases h; simp [hop] at hx'
      · intro args h; cases h; simp [hop] at hx'
      · intro base k h; cases h; simp [hop] at hx'
      · intro base ix h; cases h; simp [hop] at hx'
      · intro h; cases h; simp [hop] at hx'

/-- A Phi's token anywhere is in the abstract state at its block's
entry, where the edges join. -/
theorem Support.phi_vals {p : Prog} (hwf : p.wf = true)
    (hshape : Shape p) {b v : Nat} {t : Token}
    (hv : v ∈ phisOf p b) {pt : Point}
    (h : Support p pt (.inl (v, t))) :
    (abstractStates p (b, 0)).vals v t := by
  obtain ⟨edges, hedge⟩ := wf_phi_op hwf hv
  have key : ∀ (pt : Point) (s : (Nat × Token) ⊕ (ACell × Token)),
      Support p pt s → s = .inl (v, t) →
      (abstractStates p (b, 0)).vals v t := by
    intro pt s h
    induction h with
    | valDerivedRoot hop =>
      intro hs
      cases hs
      rw [hedge] at hop
      cases hop
    | valDerivedField hop hsel h ih =>
      intro hs
      cases hs
      rw [hedge] at hop
      cases hop
    | valDerivedIndex hop hsel h ih =>
      intro hs
      cases hs
      rw [hedge] at hop
      cases hop
    | valDerivedLitParam hop ha h ih =>
      intro hs
      cases hs
      rw [hedge] at hop
      cases hop
    | valSequentialVal hx hres h ht ih =>
      rename_i bb i x y w tt
      intro hs
      cases hs
      rcases hres with rfl | ⟨param, arg, hlit, rfl⟩
      · obtain ⟨op, hop, hphi, -⟩ :=
          wf_instr_op hwf (List.mem_of_getElem? hx)
        rw [hedge] at hop
        cases hop
        exact absurd rfl (hphi edges)
      · have hc := Prog.wf_core hwf
        unfold Prog.wfCore at hc
        simp only [Bool.and_eq_true] at hc
        have hx' := (List.all_eq_true.1 hc.1.1.2) (Op.litCall v arg)
          (List.mem_of_getElem? hlit)
        cases hp : p.ops[v]? with
        | none => simp [hp] at hx'
        | some op =>
          cases op <;> simp [hp] at hx'
          rw [hedge] at hp
          cases hp
    | valSequentialCell hx hres h ht ih =>
      rename_i bb i x y c tt
      intro hs
      cases hs
      rcases hres with rfl | ⟨param, arg, hlit, rfl⟩
      · obtain ⟨op, hop, hphi, -⟩ :=
          wf_instr_op hwf (List.mem_of_getElem? hx)
        rw [hedge] at hop
        cases hop
        exact absurd rfl (hphi edges)
      · have hc := Prog.wf_core hwf
        unfold Prog.wfCore at hc
        simp only [Bool.and_eq_true] at hc
        have hx' := (List.all_eq_true.1 hc.1.1.2) (Op.litCall v arg)
          (List.mem_of_getElem? hlit)
        cases hp : p.ops[v]? with
        | none => simp [hp] at hx'
        | some op =>
          cases op <;> simp [hp] at hx'
          rw [hedge] at hp
          cases hp
    | valSequentialLeaf hx hres ht hleaf =>
      rename_i bb i x y tt
      intro hs
      cases hs
      rcases hres with rfl | ⟨param, arg, hlit, rfl⟩
      · obtain ⟨op, hop, hphi, -⟩ :=
          wf_instr_op hwf (List.mem_of_getElem? hx)
        rw [hedge] at hop
        cases hop
        exact absurd rfl (hphi edges)
      · have hc := Prog.wf_core hwf
        unfold Prog.wfCore at hc
        simp only [Bool.and_eq_true] at hc
        have hx' := (List.all_eq_true.1 hc.1.1.2) (Op.litCall v arg)
          (List.mem_of_getElem? hlit)
        cases hp : p.ops[v]? with
        | none => simp [hp] at hx'
        | some op =>
          cases op <;> simp [hp] at hx'
          rw [hedge] at hp
          cases hp
    | valSequentialSame hx h ht ih =>
      intro hs
      exact ih hs
    | valCallFnBody hx hop hbb h ih =>
      intro hs
      exact ih hs
    | valEnter hq hrel hphi h ih =>
      rename_i q bb y c tt
      intro hs
      cases hs
      rcases hphi with hy | rfl
      · have hbb : bb = b :=
          hshape.2.2.2.2.2.2.2.2.1 bb b v hy hv
        subst hbb
        have ht : (abstractStates p (exitPoint p q)).vals c t :=
          h.abstract
        exact (enterBlock_le_abstractStates_of_pred hq).1 v t
          (hrel _ ht)
      · exact ih rfl
    | valClosure he hcomp h ih =>
      intro hs
      exact ih hs
    | valEscaping hbb h ih =>
      intro hs
      exact ih hs
    | cellInitial hobj =>
      intro hs
      cases hs
    | cellSequentialCell hx h ht ih =>
      intro hs
      cases hs
    | cellSequentialVal hx h ht ih =>
      intro hs
      cases hs
    | cellSequentialLeaf hx ht hleaf =>
      intro hs
      cases hs
    | cellCallFnBody hx hop hbb h ih =>
      intro hs
      cases hs
    | cellEnter hq h ih =>
      intro hs
      cases hs
    | cellClosure he hcomp h ih =>
      intro hs
      cases hs
    | cellEscaping hbb h ih =>
      intro hs
      cases hs
  exact key pt _ h rfl


/-- An instruction's token anywhere is in the abstract state after
it, where its transfer joins. -/
theorem Support.instr_vals_after {p : Prog} (hwf : p.wf = true)
    (hshape : Shape p)
    {b i x : Nat} {t : Token}
    (hx : (instrsOf p b)[i]? = some x) {pt : Point}
    (h : Support p pt (.inl (x, t))) :
    (abstractStates p (b, i + 1)).vals x t := by
  have key : ∀ (pt : Point) (s : (Nat × Token) ⊕ (ACell × Token)),
      Support p pt s → s = .inl (x, t) →
      (abstractStates p (b, i + 1)).vals x t := by
    intro pt s h
    induction h with
    | valDerivedRoot hop =>
      intro hs
      cases hs
      rename_i known
      cases known with
      | false =>
        obtain ⟨op, hopx, -, -, -, -, hroot⟩ :=
          wf_instr_op hwf (List.mem_of_getElem? hx)
        rw [hop] at hopx
        cases hopx
        exact absurd rfl hroot
      | true =>
        apply (closed_abstractStates p _).1
        show derivedVals p (abstractStates p (b, i + 1)) x _
        unfold derivedVals
        simp [hop]
    | valDerivedField hop hsel h ih =>
      intro hs
      cases hs
      obtain ⟨op, hopx, -, -, hfield, -⟩ :=
        wf_instr_op hwf (List.mem_of_getElem? hx)
      rw [hop] at hopx
      cases hopx
      exact absurd rfl (hfield _ _)
    | valDerivedIndex hop hsel h ih =>
      intro hs
      cases hs
      obtain ⟨op, hopx, -, -, -, hindex, -⟩ :=
        wf_instr_op hwf (List.mem_of_getElem? hx)
      rw [hop] at hopx
      cases hopx
      exact absurd rfl (hindex _ _)
    | valDerivedLitParam hop ha h ih =>
      intro hs
      cases hs
      obtain ⟨op, hopx, -, hparam, -⟩ :=
        wf_instr_op hwf (List.mem_of_getElem? hx)
      rw [hop] at hopx
      cases hopx
      exact absurd rfl (hparam _)
    | valSequentialVal hx' hres h ht ih =>
      rename_i bb ii xx y w tt
      intro hs
      cases hs
      rcases hres with rfl | ⟨param, arg, hlit, rfl⟩
      · obtain ⟨rfl, rfl⟩ :=
          hshape.2.2.2.2.2.2.2.1 bb ii b i x hx' hx
        exact sequential_vals_le_abstractStates hx ht
      · obtain ⟨args, hpar, -⟩ := Prog.wf_lit hwf hlit
        obtain ⟨op, hopx, -, hparam, -⟩ :=
          wf_instr_op hwf (List.mem_of_getElem? hx)
        rw [hpar] at hopx
        cases hopx
        exact absurd rfl (hparam args)
    | valSequentialCell hx' hres h ht ih =>
      rename_i bb ii xx y c tt
      intro hs
      cases hs
      rcases hres with rfl | ⟨param, arg, hlit, rfl⟩
      · obtain ⟨rfl, rfl⟩ :=
          hshape.2.2.2.2.2.2.2.1 bb ii b i x hx' hx
        exact sequential_vals_le_abstractStates hx ht
      · obtain ⟨args, hpar, -⟩ := Prog.wf_lit hwf hlit
        obtain ⟨op, hopx, -, hparam, -⟩ :=
          wf_instr_op hwf (List.mem_of_getElem? hx)
        rw [hpar] at hopx
        cases hopx
        exact absurd rfl (hparam args)
    | valSequentialLeaf hx' hres ht hleaf =>
      rename_i bb ii xx y tt
      intro hs
      cases hs
      rcases hres with rfl | ⟨param, arg, hlit, rfl⟩
      · obtain ⟨rfl, rfl⟩ :=
          hshape.2.2.2.2.2.2.2.1 bb ii b i x hx' hx
        exact sequential_vals_le_abstractStates hx ht
      · obtain ⟨args, hpar, -⟩ := Prog.wf_lit hwf hlit
        obtain ⟨op, hopx, -, hparam, -⟩ :=
          wf_instr_op hwf (List.mem_of_getElem? hx)
        rw [hpar] at hopx
        cases hopx
        exact absurd rfl (hparam args)
    | valSequentialSame hx' h ht ih =>
      intro hs
      exact ih hs
    | valCallFnBody hx' hop hbb h ih =>
      intro hs
      exact ih hs
    | valEnter hq hrel hphi h ih =>
      rename_i q bb y c tt
      intro hs
      cases hs
      rcases hphi with hy | rfl
      · obtain ⟨edges, hedge⟩ := wf_phi_op hwf hy
        obtain ⟨op, hopx, hphi', -⟩ :=
          wf_instr_op hwf (List.mem_of_getElem? hx)
        rw [hedge] at hopx
        cases hopx
        exact absurd rfl (hphi' edges)
      · exact ih rfl
    | valClosure he hcomp h ih =>
      intro hs
      exact ih hs
    | valEscaping hbb h ih =>
      intro hs
      exact ih hs
    | cellInitial hobj =>
      intro hs
      cases hs
    | cellSequentialCell hx' h ht ih =>
      intro hs
      cases hs
    | cellSequentialVal hx' h ht ih =>
      intro hs
      cases hs
    | cellSequentialLeaf hx' ht hleaf =>
      intro hs
      cases hs
    | cellCallFnBody hx' hop hbb h ih =>
      intro hs
      cases hs
    | cellEnter hq h ih =>
      intro hs
      cases hs
    | cellClosure he hcomp h ih =>
      intro hs
      cases hs
    | cellEscaping hbb h ih =>
      intro hs
      cases hs
  exact key pt _ h rfl



theorem chainOrigin_call {p : Prog} {f r x : Nat}
    (h : chainOrigin p f r = some x) :
    ∃ ei recv fresh, p.ops[r]? = some (.call ei recv fresh) := by
  cases f with
  | zero => cases h
  | succ f =>
    unfold chainOrigin at h
    cases hop : p.ops[r]? with
    | none => rw [hop] at h; cases h
    | some op =>
      cases op with
      | call ei recv fresh => exact ⟨ei, recv, fresh, rfl⟩
      | _ => rw [hop] at h; cases h

/-- Entering a successor block preserves the invariant: the Phis
take their edge values, whose tokens the enter component joins,
and every other holder is the holder it was. -/
theorem Inv.step_enter {p : Prog} (hwf : p.wf = true)
    (hshape : Shape p) {s : CState} (h : Inv p s)
    {b : Nat} {blk : Block}
    (hidx : (instrsOf p s.blk)[s.idx]? = none)
    (hsucc : b ∈ p.succsOf s.blk)
    (hblk : p.blocks[b]? = some blk) :
    ∃ h' : Inv p { s with
      blk := b, idx := 0, prev := s.blk,
      env := fun y => if y ∈ blk.phis then
        (match p.ops[y]? with
         | some (.phi edges) =>
           (edges[blk.preds.idxOf s.blk]?).map s.env |>.getD (s.env y)
         | _ => s.env y)
        else s.env y,
      defs := fun y => if y ∈ blk.phis then
        (match p.ops[y]? with
         | some (.phi edges) =>
           (match edges[blk.preds.idxOf s.blk]? with
            | some c => s.defs c | none => False)
         | _ => False)
        else s.defs y },
      h'.R = h.R ∧ h'.ghost = h.ghost ∧
      h'.a = abstractStates p (b, 0) := by
  generalize hs' : ({ s with
    blk := b, idx := 0, prev := s.blk,
    env := fun y => if y ∈ blk.phis then
      (match p.ops[y]? with
       | some (.phi edges) =>
         (edges[blk.preds.idxOf s.blk]?).map s.env |>.getD (s.env y)
       | _ => s.env y)
      else s.env y,
    defs := fun y => if y ∈ blk.phis then
      (match p.ops[y]? with
       | some (.phi edges) =>
         (match edges[blk.preds.idxOf s.blk]? with
          | some c => s.defs c | none => False)
       | _ => False)
      else s.defs y } : CState) = s'
  have hb_len : b < p.blocks.length :=
    (List.getElem?_eq_some_iff.1 hblk).1
  have hs_len : s.blk < p.blocks.length := h.pointValid.1
  obtain ⟨blk0, hblk0⟩ : ∃ blk0, p.blocks[s.blk]? = some blk0 :=
    ⟨_, List.getElem?_eq_some_iff.2 ⟨hs_len, rfl⟩⟩
  have hsucc' : b ∈ blk0.succs := by
    unfold Prog.succsOf at hsucc
    rw [hblk0] at hsucc
    simpa only [Option.map_some, Option.getD_some] using hsucc
  obtain ⟨blk', hblk', hpred⟩ := Prog.wf_succ hwf hblk0 hsucc'
  rw [hblk] at hblk'
  cases hblk'
  have hregion : regionSame p s.blk b :=
    hshape.2.2.2.2.2.2.2.2.2.1 s.blk blk0 b hblk0 hsucc'
  have hidxlen : s.idx = (instrsOf p s.blk).length := by
    have hle := h.pointValid.2
    have hge : (instrsOf p s.blk).length ≤ s.idx :=
      List.getElem?_eq_none_iff.1 hidx
    exact Nat.le_antisymm hle hge
  have ha_le_exit : h.a.le (abstractStates p (exitPoint p s.blk)) := by
    rcases h.a_le with hle | ⟨-, hsuccs, -, -, -⟩
    · have hpt : (s.blk, s.idx) = exitPoint p s.blk := by
        unfold exitPoint
        rw [hidxlen]
      rw [hpt] at hle
      exact hle
    · rw [hsuccs] at hsucc
      cases hsucc
  have henter_le : (enterBlock p s.blk b
      (abstractStates p (exitPoint p s.blk))).le
      (abstractStates p (b, 0)) :=
    enterBlock_le_abstractStates_of_pred (by
      simp only [hblk, Option.map_some, Option.getD_some]
      exact hpred)
  have hphi_edge : ∀ v ∈ blk.phis, ∃ edges c,
      p.ops[v]? = some (.phi edges) ∧
      edges[blk.preds.idxOf s.blk]? = some c ∧
      s'.env v = s.env c ∧ (s'.defs v ↔ s.defs c) ∧
      (abstractStates p (exitPoint p s.blk)).defs c ∧
      c ∈ operandsOf p v := by
    intro v hv
    obtain ⟨edges, hedge⟩ := wf_phi_op hwf (by
      unfold phisOf
      rw [hblk]
      simpa only [Option.map_some, Option.getD_some] using hv)
    obtain ⟨c, hc, hdefs_c⟩ :=
      hshape.2.2.2.2.2.2.2.2.2.2.2.2 b s.blk v blk edges hblk hpred
        hv hedge
    refine ⟨edges, c, hedge, hc, ?_, ?_, hdefs_c, ?_⟩
    · rw [← hs']
      simp only [hv, if_true, hedge, hc, Option.map_some,
        Option.getD_some]
    · rw [← hs']
      simp only [hv, if_true, hedge, hc]
    · unfold operandsOf
      rw [hedge]
      exact List.mem_of_getElem? hc
  have henv_nonphi : ∀ v, v ∉ blk.phis → s'.env v = s.env v := by
    intro v hv
    rw [← hs']
    simp only [hv, if_false]
  have hdefs_nonphi : ∀ v, v ∉ blk.phis → (s'.defs v ↔ s.defs v) := by
    intro v hv
    rw [← hs']
    simp only [hv, if_false]
  have hnotphi_of_op : ∀ v op, p.ops[v]? = some op →
      (∀ edges, op ≠ .phi edges) → v ∉ blk.phis := by
    intro v op hop hphi hv
    obtain ⟨edges, hedge⟩ := wf_phi_op hwf (by
      unfold phisOf
      rw [hblk]
      simpa only [Option.map_some, Option.getD_some] using hv)
    rw [hop] at hedge
    cases hedge
    exact hphi edges rfl
  have halphaDefs' : ∀ v, s'.defs v →
      (abstractStates p (b, 0)).defs v := by
    intro v hv
    by_cases hphi : v ∈ blk.phis
    · obtain ⟨edges, c, hedge, hc, -, -, hdefs_c, -⟩ :=
        hphi_edge v hphi
      apply henter_le.2.2.2.2
      unfold enterBlock
      rw [hblk]
      simp only [hphi, if_true, hedge, hc]
      exact hdefs_c
    · exact defs_enter hblk hpred hphi
        (ha_le_exit.2.2.2.2 v
          (h.alpha.2.1 v ((hdefs_nonphi v hphi).1 hv)))
  have halphaVals' : ∀ v, s'.defs v →
      ∃ t, ValToken p h.R s'.iv (s'.env v) t ∧
        (abstractStates p (b, 0)).vals v t := by
    intro v hv
    by_cases hphi : v ∈ blk.phis
    · obtain ⟨edges, c, hedge, hc, henv, hdefs, -, -⟩ :=
        hphi_edge v hphi
      obtain ⟨t, ht, ha⟩ := h.alpha.1 c (hdefs.1 hv)
      refine ⟨t, ?_, henter_le.1 v t ?_⟩
      · rw [henv]
        have hiv : s'.iv = s.iv := by rw [← hs']
        rw [hiv]
        exact ht
      · unfold enterBlock
        rw [hblk]
        simp only [hphi, if_true, hedge, hc]
        exact ha_le_exit.1 c t ha
    · obtain ⟨t, ht, ha⟩ :=
        h.alpha.1 v ((hdefs_nonphi v hphi).1 hv)
      refine ⟨t, ?_, henter_le.1 v t ?_⟩
      · rw [henv_nonphi v hphi]
        have hiv : s'.iv = s.iv := by rw [← hs']
        rw [hiv]
        exact ht
      · unfold enterBlock
        rw [hblk]
        simp only [hphi, if_false]
        exact ha_le_exit.1 v t ha
  have hprovAll' : ∀ o, ∃ q, (abstractStates p (b, 0)).prov o q := by
    intro o
    obtain ⟨q, hq⟩ := h.provAll o
    refine ⟨q, henter_le.2.2.1 o q ?_⟩
    unfold enterBlock
    rw [hblk]
    exact ha_le_exit.2.2.1 o q hq
  have hsnap' : ∀ m e, p.ops[m]? = some (Op.mkClosure e) →
      s'.defs m → ∃ env defs, s'.env m = .closure e env defs ∧
        ∀ v, defs v → capturedBy p e v = true ∧ s'.defs v ∧
          ∃ known inst, p.ops[v]? = some (.root known) ∧
            env v = .addr inst [] ∧ h.R inst (rootObj v known) := by
    intro m e hm hdefs
    have hphi : m ∉ blk.phis :=
      hnotphi_of_op m _ hm (fun edges hcon => by cases hcon)
    obtain ⟨env, defs, henv, hshape'⟩ :=
      h.snapShape m e hm ((hdefs_nonphi m hphi).1 hdefs)
    refine ⟨env, defs, by rw [henv_nonphi m hphi]; exact henv,
      fun v hv => ?_⟩
    obtain ⟨hcap, hdefsv, known, inst, hr, henvv, hR⟩ :=
      hshape' v hv
    have hphiv : v ∉ blk.phis :=
      hnotphi_of_op v _ hr (fun edges hcon => by cases hcon)
    exact ⟨hcap, (hdefs_nonphi v hphiv).2 hdefsv, known, inst, hr,
      henvv, hR⟩
  have hdefer' : ∀ d ∈ s'.defers, ∃ m : Nat,
      p.ops[m]? = some (Op.mkClosure d.1) ∧
      (∃ b i x : Nat, (instrsOf p b)[i]? = some x ∧
        p.ops[x]? = some (Op.deferFn d.1)) ∧
      ∀ v, d.2.2 v → capturedBy p d.1 v = true ∧
        ∃ known inst, p.ops[v]? = some (.root known) ∧
          d.2.1 v = .addr inst [] ∧ h.R inst (rootObj v known) := by
    intro d hd
    have hd' : d ∈ s.defers := by
      rw [← hs'] at hd
      exact hd
    exact h.deferShape d hd'
  have hframePersist' : ∀ f ∈ s'.frames, ∀ v, f.defs v →
      (abstractStates p (b, 0)).defs v ∧
      ∀ t, (abstractStates p (f.blk, f.idx)).vals v t →
        (abstractStates p (b, 0)).vals v t := by
    intro f hf v hv
    have hf' : f ∈ s.frames := by
      rw [← hs'] at hf
      exact hf
    obtain ⟨hdefs_a, hvals_a⟩ := h.framePersist f hf' v hv
    constructor
    · by_cases hphi : v ∈ blk.phis
      · obtain ⟨edges, c, hedge, hc, -, -, hdefs_c, -⟩ :=
          hphi_edge v hphi
        apply henter_le.2.2.2.2
        unfold enterBlock
        rw [hblk]
        simp only [hphi, if_true, hedge, hc]
        exact hdefs_c
      · exact defs_enter hblk hpred hphi
          (ha_le_exit.2.2.2.2 v hdefs_a)
    · intro t ht
      by_cases hphi : v ∈ blk.phis
      · exact (ValSupport.of_abstract hwf ht).phi_vals hwf hshape
          (by
            unfold phisOf
            rw [hblk]
            simpa only [Option.map_some, Option.getD_some] using hphi)
      · apply henter_le.1
        unfold enterBlock
        rw [hblk]
        simp only [hphi, if_false]
        exact ha_le_exit.1 v t (hvals_a t ht)
  have hrootHolderDefs' : ∀ r known,
      p.ops[r]? = some (.root known) →
      (∃ inst, (s'.defs r ∧ s'.env r = .addr inst []) ∨
        (∃ f ∈ s'.frames, f.defs r ∧ f.env r = .addr inst []) ∨
        (∃ d ∈ s'.defers, d.2.2 r ∧ d.2.1 r = .addr inst []) ∨
        (∃ m e env defs, s'.defs m ∧
          p.ops[m]? = some (Op.mkClosure e) ∧
          s'.env m = .closure e env defs ∧ defs r ∧
          env r = .addr inst [])) →
      (abstractStates p (b, 0)).defs r := by
    intro r known hr hsrc
    have hphi : r ∉ blk.phis :=
      hnotphi_of_op r _ hr (fun edges hcon => by cases hcon)
    apply defs_enter hblk hpred hphi
    apply ha_le_exit.2.2.2.2
    apply h.rootHolderDefs r known hr
    obtain ⟨inst, hsrc⟩ := hsrc
    refine ⟨inst, ?_⟩
    rcases hsrc with ⟨hdefs, henv⟩ | hsrc | hsrc | hsrc
    · exact Or.inl ⟨(hdefs_nonphi r hphi).1 hdefs, by
        rw [henv_nonphi r hphi] at henv
        exact henv⟩
    · obtain ⟨f, hf, hdefs, henv⟩ := hsrc
      exact Or.inr (Or.inl ⟨f, by rw [← hs'] at hf; exact hf,
        hdefs, henv⟩)
    · obtain ⟨d, hd, hdefs, henv⟩ := hsrc
      exact Or.inr (Or.inr (Or.inl ⟨d, by
        rw [← hs'] at hd; exact hd, hdefs, henv⟩))
    · obtain ⟨m, e, env, defs, hdefs, hm, henv, hdefsr, henvr⟩ :=
        hsrc
      have hphim : m ∉ blk.phis :=
        hnotphi_of_op m _ hm (fun edges hcon => by cases hcon)
      exact Or.inr (Or.inr (Or.inr
        ⟨m, e, env, defs, (hdefs_nonphi m hphim).1 hdefs, hm, by
          rw [henv_nonphi m hphim] at henv
          exact henv, hdefsr, henvr⟩))
  have hdefsOperandOK' : ∀ v, s'.defs v → operandOK p s'.blk v := by
    intro v hv
    have hblk' : s'.blk = b := by rw [← hs']
    rw [hblk']
    by_cases hphi : v ∈ blk.phis
    · exact operandOK_of_mem_phi hshape hb_len (by
        unfold phisOf
        rw [hblk]
        simpa only [Option.map_some, Option.getD_some] using hphi)
    · exact operandOK_of_regionSame hshape hregion
        (h.defsOperandOK v ((hdefs_nonphi v hphi).1 hv))
  have hdefsShape' : ∀ v, s'.defs v →
      (∀ b k, p.ops[v]? ≠ some (.fieldAddr b k)) ∧
      (∀ b ix, p.ops[v]? ≠ some (.indexAddr b ix)) := by
    intro v hv
    by_cases hphi : v ∈ blk.phis
    · obtain ⟨edges, hedge⟩ := wf_phi_op hwf (by
        unfold phisOf
        rw [hblk]
        simpa only [Option.map_some, Option.getD_some] using hphi)
      constructor
      · intro b k hcon
        rw [hedge] at hcon
        cases hcon
      · intro b ix hcon
        rw [hedge] at hcon
        cases hcon
    · exact h.defsShape v ((hdefs_nonphi v hphi).1 hv)
  have hdefsOrigin' : ∀ v, s'.defs v → DefsOrigin p s'.blk v := by
    intro v hv
    have hblk' : s'.blk = b := by rw [← hs']
    rw [hblk']
    by_cases hphi : v ∈ blk.phis
    · exact Or.inr (Or.inl ⟨b, regionSame_refl hshape hb_len,
        Or.inr (by
          unfold phisOf
          rw [hblk]
          simpa only [Option.map_some, Option.getD_some] using hphi)⟩)
    · rcases h.defsOrigin v ((hdefs_nonphi v hphi).1 hv) with
        hroot | ⟨b', hreg, hmem⟩ | ⟨args, hparam, hclo⟩
      · exact Or.inl hroot
      · exact Or.inr (Or.inl ⟨b',
          regionSame_trans hshape (regionSame_symm hregion) hreg,
          hmem⟩)
      · refine Or.inr (Or.inr ⟨args, hparam, ?_⟩)
        rcases hregion with ⟨-, hclo'⟩ | ⟨e, he, hsbody, hbbody⟩
        · exact hclo'
        · rw [bodyBlocks_clo hsbody] at hclo
          cases hclo
  have hrootRel' : ∀ r known inst,
      p.ops[r]? = some (.root known) → s'.defs r →
      s'.env r = .addr inst [] → h.R inst (rootObj r known) := by
    intro r known inst hr hdefs henv
    have hphi : r ∉ blk.phis :=
      hnotphi_of_op r _ hr (fun edges hcon => by cases hcon)
    exact h.rootRel r known inst hr
      ((hdefs_nonphi r hphi).1 hdefs)
      (by rw [henv_nonphi r hphi] at henv; exact henv)
  have ha_eq_exit : h.a = abstractStates p (exitPoint p s.blk) := by
    rcases h.alphaPoint with heq | ⟨-, hsuccs, -, -, -⟩
    · have hpt : (s.blk, s.idx) = exitPoint p s.blk := by
        unfold exitPoint
        rw [hidxlen]
      rw [hpt] at heq
      exact heq
    · rw [hsuccs] at hsucc
      cases hsucc
  have hreach' : ∀ w T, Holder p h.R s'
      (abstractStates p (b, 0)) w T → ∀ t, T t →
      HolderReachTok p (abstractStates p (b, 0)) T t :=
    fun w T hholder t ht => holderReachTok_of_fields hwf
      (closed_abstractStates p (b, 0)) halphaDefs' hsnap' hdefer'
      hframePersist' hrootHolderDefs' hholder ht
  have horigin : ∀ w T', Holder p h.R s'
      (abstractStates p (b, 0)) w T' →
      ∃ T, Holder p h.R s h.a w T ∧ (∀ t, T t → T' t) ∧
        (∃ tok, T tok ∧ ValToken p h.R s.iv w tok) ∧
        (∀ a₁ : AState,
          (SilentCapable a₁ T' ∨ (∃ except, SilentExcept a₁ T' except) ∨
            AddressOnly T') →
          ∀ t, T' t → HolderReachTok p
            (abstractStates p (b, 0)) T' t) ∧
        (∀ a₁ : AState,
          (SilentCapable a₁ T' ∨ (∃ except, SilentExcept a₁ T' except) ∨
            AddressOnly T') →
          ∀ o, T' (.obj o) → ∃ q,
            (abstractStates p (b, 0)).prov o q) ∧
        (∀ o bobj, T' (.obj bobj) → w = .obj o →
          ValToken p h.R s'.iv w (.obj bobj) → ∃ q,
            (abstractStates p (b, 0)).prov bobj q) := by
    intro w T' hholder
    have hreach : ∀ a₁ : AState,
        (SilentCapable a₁ T' ∨
          (∃ except, SilentExcept a₁ T' except) ∨
          AddressOnly T') →
        ∀ t, T' t → HolderReachTok p
          (abstractStates p (b, 0)) T' t :=
      fun a₁ _ t ht => hreach' w T' hholder t ht
    have hprov : ∀ a₁ : AState,
        (SilentCapable a₁ T' ∨
          (∃ except, SilentExcept a₁ T' except) ∨
          AddressOnly T') →
        ∀ o, T' (.obj o) → ∃ q,
          (abstractStates p (b, 0)).prov o q :=
      fun a₁ _ o _ => hprovAll' o
    have hprov2 : ∀ o bobj, T' (.obj bobj) → w = .obj o →
        ValToken p h.R s'.iv w (.obj bobj) → ∃ q,
          (abstractStates p (b, 0)).prov bobj q :=
      fun o bobj _ _ _ => hprovAll' bobj
    cases hholder with
    | env hdefs hok =>
      rename_i v
      by_cases hphi : v ∈ blk.phis
      · obtain ⟨edges, c, hedge, hc, henv, hdefs_c, -, hoper⟩ :=
          hphi_edge v hphi
        have hok_c : operandOK p s.blk c :=
          operandOK_of_regionSame hshape (regionSame_symm hregion)
            (hshape.2.1 b v (by
              unfold phisOf
              rw [hblk]
              simpa only [Option.map_some, Option.getD_some]
                using hphi) c hoper)
        refine ⟨h.a.vals c, ?_, ?_, ?_, hreach, hprov, hprov2⟩
        · rw [henv]
          exact Holder.env (hdefs_c.1 hdefs) hok_c
        · intro t ht
          apply henter_le.1
          unfold enterBlock
          rw [hblk]
          simp only [hphi, if_true, hedge, hc]
          rw [← ha_eq_exit]
          exact ht
        · obtain ⟨tok, ht, ha⟩ := h.alpha.1 c (hdefs_c.1 hdefs)
          exact ⟨tok, ha, by rw [henv]; exact ht⟩
      · have hok_v : operandOK p s.blk v :=
          operandOK_of_regionSame hshape (regionSame_symm hregion)
            (by
              have hblk' : s'.blk = b := by rw [← hs']
              rw [hblk'] at hok
              exact hok)
        refine ⟨h.a.vals v, ?_, ?_, ?_, hreach, hprov, hprov2⟩
        · rw [henv_nonphi v hphi]
          exact Holder.env ((hdefs_nonphi v hphi).1 hdefs) hok_v
        · intro t ht
          apply henter_le.1
          unfold enterBlock
          rw [hblk]
          simp only [hphi, if_false]
          rw [← ha_eq_exit]
          exact ht
        · obtain ⟨tok, ht, ha⟩ :=
            h.alpha.1 v ((hdefs_nonphi v hphi).1 hdefs)
          exact ⟨tok, ha, by rw [henv_nonphi v hphi]; exact ht⟩
    | cell hR hpath hcell hload =>
      rename_i cc inst path
      have hcell' : s.cells (inst, path) = some w := by
        have : s'.cells = s.cells := by rw [← hs']
        rw [this] at hcell
        exact hcell
      have hload' : LoadableCell p h.R s inst cc := by
        obtain ⟨r, known, hr, hdefs, henv, hRr, hobj⟩ := hload
        have hphi : r ∉ blk.phis :=
          hnotphi_of_op r _ hr (fun edges hcon => by cases hcon)
        exact ⟨r, known, hr, (hdefs_nonphi r hphi).1 hdefs, by
          rw [henv_nonphi r hphi] at henv
          exact henv, hRr, hobj⟩
      have hpath' : PathCorr s.iv path cc.path := by
        have hiv : s'.iv = s.iv := by rw [← hs']
        rw [hiv] at hpath
        exact hpath
      refine ⟨h.a.cells cc,
        Holder.cell hR hpath' hcell' hload', ?_, ?_,
        hreach, hprov, hprov2⟩
      · intro t ht
        apply henter_le.2.1
        unfold enterBlock
        rw [hblk]
        rw [← ha_eq_exit]
        exact ht
      · obtain ⟨tok, ht, ha⟩ := h.holder_token_exists
          (Holder.cell hR hpath' hcell' hload')
        exact ⟨tok, ht, ha⟩
    | frame hf hdefs hok =>
      rename_i f v
      have hf' : f ∈ s.frames := by
        rw [← hs'] at hf
        exact hf
      refine ⟨_, Holder.frame hf' hdefs hok, fun t ht => ht, ?_, hreach, hprov, hprov2⟩
      exact h.holder_token_exists (Holder.frame hf' hdefs hok)
    | defer hd hdefs hr =>
      rename_i d v known
      have hd' : d ∈ s.defers := by
        rw [← hs'] at hd
        exact hd
      refine ⟨_, Holder.defer hd' hdefs hr, fun t ht => ht, ?_, hreach, hprov, hprov2⟩
      exact h.holder_token_exists (Holder.defer hd' hdefs hr)
    | snap hdefs hm henv hdefs' hr =>
      rename_i m e v env defs known
      have hphi : m ∉ blk.phis :=
        hnotphi_of_op m _ hm (fun edges hcon => by cases hcon)
      have hdefs_old : s.defs m := (hdefs_nonphi m hphi).1 hdefs
      have henv_old : s.env m = .closure e env defs := by
        rw [henv_nonphi m hphi] at henv
        exact henv
      refine ⟨_, Holder.snap hdefs_old hm henv_old hdefs' hr,
        fun t ht => ht, ?_, hreach, hprov, hprov2⟩
      exact h.holder_token_exists
        (Holder.snap hdefs_old hm henv_old hdefs' hr)
  have halphaAddress' : ∀ w T, Holder p h.R s'
      (abstractStates p (b, 0)) w T → AddressOnly T →
      ∀ inst path, w = .addr inst path →
      ∃ o path', T (.addr ⟨o, path'⟩) ∧
        ValToken p h.R s'.iv w (.addr ⟨o, path'⟩) ∧
        (∀ v, s'.cells (inst, path) = some v →
          ∃ t, ValToken p h.R s'.iv v t ∧
            (abstractStates p (b, 0)).cells ⟨o, path'⟩ t) ∧
        (s'.cells (inst, path) = none →
          (abstractStates p (b, 0)).cells ⟨o, path'⟩ .nil ∨
            (abstractStates p (b, 0)).cells ⟨o, path'⟩ .unknown) := by
    intro w T hholder haddr inst path hw
    obtain ⟨T₀, hholder₀, hsub, -, -, -, -⟩ := horigin w T hholder
    have haddr₀ : AddressOnly T₀ :=
      fun t ht => haddr t (hsub t ht)
    obtain ⟨o, path', htok₀, hval, hcell, hnone⟩ :=
      h.alpha.2.2.2.1 w T₀ hholder₀ haddr₀ inst path hw
    have hiv : s'.iv = s.iv := by rw [← hs']
    refine ⟨o, path', hsub _ htok₀, by rw [hiv]; exact hval, ?_, ?_⟩
    · intro v hv
      have hv' : s.cells (inst, path) = some v := by
        have hcells : s'.cells = s.cells := by rw [← hs']
        rw [hcells] at hv
        exact hv
      obtain ⟨t, ht, ha⟩ := hcell v hv'
      refine ⟨t, by rw [hiv]; exact ht, henter_le.2.1 _ t ?_⟩
      unfold enterBlock
      rw [hblk]
      rw [← ha_eq_exit]
      exact ha
    · intro hv
      have hv' : s.cells (inst, path) = none := by
        have hcells : s'.cells = s.cells := by rw [← hs']
        rw [hcells] at hv
        exact hv
      rcases hnone hv' with ha | ha
      · exact Or.inl (henter_le.2.1 _ _ (by
          unfold enterBlock
          rw [hblk]
          rw [← ha_eq_exit]
          exact ha))
      · exact Or.inr (henter_le.2.1 _ _ (by
          unfold enterBlock
          rw [hblk]
          rw [← ha_eq_exit]
          exact ha))
  have halphaRoot' : ∀ r known inst,
      p.ops[r]? = some (.root known) → s'.defs r →
      s'.env r = .addr inst [] → h.R inst (rootObj r known) →
      ∀ path path', PathCorr s'.iv path path' →
      (∀ v, s'.cells (inst, path) = some v →
        ∃ t, ValToken p h.R s'.iv v t ∧
          (abstractStates p (b, 0)).cells
            ⟨rootObj r known, path'⟩ t) ∧
      (s'.cells (inst, path) = none →
        (abstractStates p (b, 0)).cells
            ⟨rootObj r known, path'⟩ .nil ∨
          (abstractStates p (b, 0)).cells
            ⟨rootObj r known, path'⟩ .unknown) := by
    intro r known inst hr hdefs henv hR path path' hpath
    have hphi : r ∉ blk.phis :=
      hnotphi_of_op r _ hr (fun edges hcon => by cases hcon)
    have hiv : s'.iv = s.iv := by rw [← hs']
    rw [hiv] at hpath
    obtain ⟨hcell, hnone⟩ := h.alpha.2.2.2.2.1 r known inst hr
      ((hdefs_nonphi r hphi).1 hdefs)
      (by rw [henv_nonphi r hphi] at henv; exact henv) hR path
      path' hpath
    constructor
    · intro v hv
      have hv' : s.cells (inst, path) = some v := by
        have hcells : s'.cells = s.cells := by rw [← hs']
        rw [hcells] at hv
        exact hv
      obtain ⟨t, ht, ha⟩ := hcell v hv'
      refine ⟨t, by rw [hiv]; exact ht, henter_le.2.1 _ t ?_⟩
      unfold enterBlock
      rw [hblk]
      rw [← ha_eq_exit]
      exact ha
    · intro hv
      have hv' : s.cells (inst, path) = none := by
        have hcells : s'.cells = s.cells := by rw [← hs']
        rw [hcells] at hv
        exact hv
      rcases hnone hv' with ha | ha
      · exact Or.inl (henter_le.2.1 _ _ (by
          unfold enterBlock
          rw [hblk]
          rw [← ha_eq_exit]
          exact ha))
      · exact Or.inr (henter_le.2.1 _ _ (by
          unfold enterBlock
          rw [hblk]
          rw [← ha_eq_exit]
          exact ha))
  have halphaCells' : ∀ inst path o path', h.R inst o →
      PathCorr s'.iv path path' →
      ∀ w T path₀, Holder2 p h.R s' (abstractStates p (b, 0)) w T →
      w = .addr inst path₀ →
      (∃ o' path'', T (.addr ⟨o', path''⟩) ∧ h.R inst o' ∧
        (∀ v, s'.cells (inst, path) = some v →
          ∃ t, ValToken p h.R s'.iv v t ∧
            (abstractStates p (b, 0)).cells ⟨o, path'⟩ t) ∧
        (s'.cells (inst, path) = none →
          (abstractStates p (b, 0)).cells ⟨o, path'⟩ .nil ∨
            (abstractStates p (b, 0)).cells ⟨o, path'⟩ .unknown)) ∨
      (T .unknown ∧
        (∀ v, s'.cells (inst, path) = some v →
          ∃ t, ValToken p h.R s'.iv v t ∧
            ((abstractStates p (b, 0)).cells ⟨o, path'⟩ t ∨
              t = .unknown)) ∧
        (s'.cells (inst, path) = none →
          (abstractStates p (b, 0)).cells ⟨o, path'⟩ .nil ∨
            (abstractStates p (b, 0)).cells ⟨o, path'⟩ .unknown ∨
            True)) := by
    intro inst path o path' hR hpath w T path₀ hholder hw
    have hiv : s'.iv = s.iv := by rw [← hs']
    rw [hiv] at hpath
    have horigin2 : ∃ T₀, Holder2 p h.R s h.a w T₀ ∧
        ∀ t, T₀ t → T t := by
      cases hholder with
      | env hdefs hok =>
        rename_i v
        by_cases hphi : v ∈ blk.phis
        · obtain ⟨edges, c, hedge, hc, henv, hdefs_c, -, hoper⟩ :=
            hphi_edge v hphi
          have hok_c : operandOK p s.blk c :=
            operandOK_of_regionSame hshape
              (regionSame_symm hregion)
              (hshape.2.1 b v (by
                unfold phisOf
                rw [hblk]
                simpa only [Option.map_some, Option.getD_some]
                  using hphi) c hoper)
          refine ⟨h.a.vals c, ?_, ?_⟩
          · rw [henv]
            exact Holder2.env (hdefs_c.1 hdefs) hok_c
          · intro t ht
            apply henter_le.1
            unfold enterBlock
            rw [hblk]
            simp only [hphi, if_true, hedge, hc]
            rw [← ha_eq_exit]
            exact ht
        · have hok_v : operandOK p s.blk v :=
            operandOK_of_regionSame hshape
              (regionSame_symm hregion)
              (by
                have hblk' : s'.blk = b := by rw [← hs']
                rw [hblk'] at hok
                exact hok)
          refine ⟨h.a.vals v, ?_, ?_⟩
          · rw [henv_nonphi v hphi]
            exact Holder2.env ((hdefs_nonphi v hphi).1 hdefs) hok_v
          · intro t ht
            apply henter_le.1
            unfold enterBlock
            rw [hblk]
            simp only [hphi, if_false]
            rw [← ha_eq_exit]
            exact ht
      | cell hRcc hpathcc hcell =>
        rename_i cc inst₁ path₁
        have hcell' : s.cells (inst₁, path₁) = some w := by
          have hcells : s'.cells = s.cells := by rw [← hs']
          rw [hcells] at hcell
          exact hcell
        have hpathcc' : PathCorr s.iv path₁ cc.path := by
          rw [hiv] at hpathcc
          exact hpathcc
        refine ⟨h.a.cells cc,
          Holder2.cell hRcc hpathcc' hcell', ?_⟩
        intro t ht
        apply henter_le.2.1
        unfold enterBlock
        rw [hblk]
        rw [← ha_eq_exit]
        exact ht
      | frame hf hdefs hok =>
        rename_i f v
        have hf' : f ∈ s.frames := by
          rw [← hs'] at hf
          exact hf
        exact ⟨_, Holder2.frame hf' hdefs hok, fun t ht => ht⟩
      | defer hd hdefs hr =>
        rename_i d v known
        have hd' : d ∈ s.defers := by
          rw [← hs'] at hd
          exact hd
        exact ⟨_, Holder2.defer hd' hdefs hr, fun t ht => ht⟩
      | snap hdefs hm henv hdefs' hr =>
        rename_i m e v env defs known
        have hphi : m ∉ blk.phis :=
          hnotphi_of_op m _ hm (fun edges hcon => by cases hcon)
        have hdefs_old : s.defs m :=
          (hdefs_nonphi m hphi).1 hdefs
        have henv_old : s.env m = .closure e env defs := by
          rw [henv_nonphi m hphi] at henv
          exact henv
        exact ⟨_, Holder2.snap hdefs_old hm henv_old hdefs' hr,
          fun t ht => ht⟩
    obtain ⟨T₀, hholder₀, hsub⟩ := horigin2
    have hcell_mono : ∀ q t, h.a.cells q t →
        (abstractStates p (b, 0)).cells q t := by
      intro q t ht
      apply henter_le.2.1
      unfold enterBlock
      rw [hblk]
      rw [← ha_eq_exit]
      exact ht
    rcases h.alpha.2.2.2.2.2 inst path o path' hR hpath w T₀ path₀
        hholder₀ hw with
      ⟨o', path'', htok, hR₀, hsome, hnone⟩ |
      ⟨hunknown, hsome, hnone⟩
    · refine Or.inl ⟨o', path'', hsub _ htok, hR₀, ?_, ?_⟩
      · intro v hv
        have hv' : s.cells (inst, path) = some v := by
          have hcells : s'.cells = s.cells := by rw [← hs']
          rw [hcells] at hv
          exact hv
        obtain ⟨t, ht, ha⟩ := hsome v hv'
        exact ⟨t, by rw [hiv]; exact ht, hcell_mono _ t ha⟩
      · intro hv
        have hv' : s.cells (inst, path) = none := by
          have hcells : s'.cells = s.cells := by rw [← hs']
          rw [hcells] at hv
          exact hv
        rcases hnone hv' with ha | ha
        · exact Or.inl (hcell_mono _ _ ha)
        · exact Or.inr (hcell_mono _ _ ha)
    · refine Or.inr ⟨hsub _ hunknown, ?_, ?_⟩
      · intro v hv
        have hv' : s.cells (inst, path) = some v := by
          have hcells : s'.cells = s.cells := by rw [← hs']
          rw [hcells] at hv
          exact hv
        obtain ⟨t, ht, ha⟩ := hsome v hv'
        refine ⟨t, by rw [hiv]; exact ht, ?_⟩
        rcases ha with ha | rfl
        · exact Or.inl (hcell_mono _ t ha)
        · exact Or.inr rfl
      · intro hv
        exact Or.inr (Or.inr True.intro)
  have horigin2 : ∀ w T', Holder2 p h.R s'
      (abstractStates p (b, 0)) w T' →
      (∃ T, Holder2 p h.R s h.a w T ∧ (∀ t, T t → T' t) ∧
        (∃ tok, T tok ∧ ValToken p h.R s.iv w tok)) ∨
        HolderDirect p h.R s' (abstractStates p (b, 0)) h.ghost
          w T' := by
    intro w T' hholder
    cases hholder with
    | env hdefs hok =>
      rename_i v
      by_cases hphi : v ∈ blk.phis
      · obtain ⟨edges, c, hedge, hc, henv, hdefs_c, -, hoper⟩ :=
          hphi_edge v hphi
        have hok_c : operandOK p s.blk c :=
          operandOK_of_regionSame hshape (regionSame_symm hregion)
            (hshape.2.1 b v (by
              unfold phisOf
              rw [hblk]
              simpa only [Option.map_some, Option.getD_some]
                using hphi) c hoper)
        refine Or.inl ⟨h.a.vals c, ?_, ?_, ?_⟩
        · rw [henv]
          exact Holder2.env (hdefs_c.1 hdefs) hok_c
        · intro t ht
          apply henter_le.1
          unfold enterBlock
          rw [hblk]
          simp only [hphi, if_true, hedge, hc]
          rw [← ha_eq_exit]
          exact ht
        · obtain ⟨tok, ht, ha⟩ := h.alpha.1 c (hdefs_c.1 hdefs)
          exact ⟨tok, ha, by rw [henv]; exact ht⟩
      · have hok_v : operandOK p s.blk v :=
          operandOK_of_regionSame hshape (regionSame_symm hregion)
            (by
              have hblk' : s'.blk = b := by rw [← hs']
              rw [hblk'] at hok
              exact hok)
        refine Or.inl ⟨h.a.vals v, ?_, ?_, ?_⟩
        · rw [henv_nonphi v hphi]
          exact Holder2.env ((hdefs_nonphi v hphi).1 hdefs) hok_v
        · intro t ht
          apply henter_le.1
          unfold enterBlock
          rw [hblk]
          simp only [hphi, if_false]
          rw [← ha_eq_exit]
          exact ht
        · obtain ⟨tok, ht, ha⟩ :=
            h.alpha.1 v ((hdefs_nonphi v hphi).1 hdefs)
          exact ⟨tok, ha, by rw [henv_nonphi v hphi]; exact ht⟩
    | cell hR hpath hcell =>
      rename_i cc inst path
      have hcell' : s.cells (inst, path) = some w := by
        have : s'.cells = s.cells := by rw [← hs']
        rw [this] at hcell
        exact hcell
      have hpath' : PathCorr s.iv path cc.path := by
        have hiv : s'.iv = s.iv := by rw [← hs']
        rw [hiv] at hpath
        exact hpath
      refine Or.inl ⟨h.a.cells cc,
        Holder2.cell hR hpath' hcell', ?_, ?_⟩
      · intro t ht
        apply henter_le.2.1
        unfold enterBlock
        rw [hblk]
        rw [← ha_eq_exit]
        exact ht
      · obtain ⟨tok, ht, ha⟩ := h.holder2_token_exists
          (Holder2.cell hR hpath' hcell')
        exact ⟨tok, ht, ha⟩
    | frame hf hdefs hok =>
      rename_i f v
      have hf' : f ∈ s.frames := by
        rw [← hs'] at hf
        exact hf
      refine Or.inl ⟨_, Holder2.frame hf' hdefs hok, fun t ht => ht, ?_⟩
      exact h.holder2_token_exists (Holder2.frame hf' hdefs hok)
    | defer hd hdefs hr =>
      rename_i d v known
      have hd' : d ∈ s.defers := by
        rw [← hs'] at hd
        exact hd
      refine Or.inl ⟨_, Holder2.defer hd' hdefs hr, fun t ht => ht, ?_⟩
      exact h.holder2_token_exists (Holder2.defer hd' hdefs hr)
    | snap hdefs hm henv hdefs' hr =>
      rename_i m e v env defs known
      have hphi : m ∉ blk.phis :=
        hnotphi_of_op m _ hm (fun edges hcon => by cases hcon)
      have hdefs_old : s.defs m := (hdefs_nonphi m hphi).1 hdefs
      have henv_old : s.env m = .closure e env defs := by
        rw [henv_nonphi m hphi] at henv
        exact henv
      refine Or.inl ⟨_, Holder2.snap hdefs_old hm henv_old hdefs' hr,
        fun t ht => ht, ?_⟩
      exact h.holder2_token_exists
        (Holder2.snap hdefs_old hm henv_old hdefs' hr)
  have halphaAddress' : ∀ w T, Holder p h.R s'
      (abstractStates p (b, 0)) w T → AddressOnly T →
      ∀ inst path, w = .addr inst path →
      ∃ o path', T (.addr ⟨o, path'⟩) ∧
        ValToken p h.R s'.iv w (.addr ⟨o, path'⟩) ∧
        (∀ v, s'.cells (inst, path) = some v →
          ∃ t, ValToken p h.R s'.iv v t ∧
            (abstractStates p (b, 0)).cells ⟨o, path'⟩ t) ∧
        (s'.cells (inst, path) = none →
          (abstractStates p (b, 0)).cells ⟨o, path'⟩ .nil ∨
            (abstractStates p (b, 0)).cells ⟨o, path'⟩ .unknown) := by
    intro w T hholder haddr inst path hw
    obtain ⟨T₀, hholder₀, hsub, -, -, -, -⟩ := horigin w T hholder
    have haddr₀ : AddressOnly T₀ :=
      fun t ht => haddr t (hsub t ht)
    obtain ⟨o, path', htok₀, hval, hcell, hnone⟩ :=
      h.alpha.2.2.2.1 w T₀ hholder₀ haddr₀ inst path hw
    have hiv : s'.iv = s.iv := by rw [← hs']
    refine ⟨o, path', hsub _ htok₀, by rw [hiv]; exact hval, ?_, ?_⟩
    · intro v hv
      have hv' : s.cells (inst, path) = some v := by
        have hcells : s'.cells = s.cells := by rw [← hs']
        rw [hcells] at hv
        exact hv
      obtain ⟨t, ht, ha⟩ := hcell v hv'
      refine ⟨t, by rw [hiv]; exact ht, henter_le.2.1 _ t ?_⟩
      unfold enterBlock
      rw [hblk]
      rw [← ha_eq_exit]
      exact ha
    · intro hv
      have hv' : s.cells (inst, path) = none := by
        have hcells : s'.cells = s.cells := by rw [← hs']
        rw [hcells] at hv
        exact hv
      rcases hnone hv' with ha | ha
      · exact Or.inl (henter_le.2.1 _ _ (by
          unfold enterBlock
          rw [hblk]
          rw [← ha_eq_exit]
          exact ha))
      · exact Or.inr (henter_le.2.1 _ _ (by
          unfold enterBlock
          rw [hblk]
          rw [← ha_eq_exit]
          exact ha))
  have halphaRoot' : ∀ r known inst,
      p.ops[r]? = some (.root known) → s'.defs r →
      s'.env r = .addr inst [] → h.R inst (rootObj r known) →
      ∀ path path', PathCorr s'.iv path path' →
      (∀ v, s'.cells (inst, path) = some v →
        ∃ t, ValToken p h.R s'.iv v t ∧
          (abstractStates p (b, 0)).cells
            ⟨rootObj r known, path'⟩ t) ∧
      (s'.cells (inst, path) = none →
        (abstractStates p (b, 0)).cells
            ⟨rootObj r known, path'⟩ .nil ∨
          (abstractStates p (b, 0)).cells
            ⟨rootObj r known, path'⟩ .unknown) := by
    intro r known inst hr hdefs henv hR path path' hpath
    have hphi : r ∉ blk.phis :=
      hnotphi_of_op r _ hr (fun edges hcon => by cases hcon)
    have hiv : s'.iv = s.iv := by rw [← hs']
    rw [hiv] at hpath
    obtain ⟨hcell, hnone⟩ := h.alpha.2.2.2.2.1 r known inst hr
      ((hdefs_nonphi r hphi).1 hdefs)
      (by rw [henv_nonphi r hphi] at henv; exact henv) hR path
      path' hpath
    constructor
    · intro v hv
      have hv' : s.cells (inst, path) = some v := by
        have hcells : s'.cells = s.cells := by rw [← hs']
        rw [hcells] at hv
        exact hv
      obtain ⟨t, ht, ha⟩ := hcell v hv'
      refine ⟨t, by rw [hiv]; exact ht, henter_le.2.1 _ t ?_⟩
      unfold enterBlock
      rw [hblk]
      rw [← ha_eq_exit]
      exact ha
    · intro hv
      have hv' : s.cells (inst, path) = none := by
        have hcells : s'.cells = s.cells := by rw [← hs']
        rw [hcells] at hv
        exact hv
      rcases hnone hv' with ha | ha
      · exact Or.inl (henter_le.2.1 _ _ (by
          unfold enterBlock
          rw [hblk]
          rw [← ha_eq_exit]
          exact ha))
      · exact Or.inr (henter_le.2.1 _ _ (by
          unfold enterBlock
          rw [hblk]
          rw [← ha_eq_exit]
          exact ha))
  have halphaCells' : ∀ inst path o path', h.R inst o →
      PathCorr s'.iv path path' →
      ∀ w T path₀, Holder2 p h.R s' (abstractStates p (b, 0)) w T →
      w = .addr inst path₀ →
      (∃ o' path'', T (.addr ⟨o', path''⟩) ∧ h.R inst o' ∧
        (∀ v, s'.cells (inst, path) = some v →
          ∃ t, ValToken p h.R s'.iv v t ∧
            (abstractStates p (b, 0)).cells ⟨o, path'⟩ t) ∧
        (s'.cells (inst, path) = none →
          (abstractStates p (b, 0)).cells ⟨o, path'⟩ .nil ∨
            (abstractStates p (b, 0)).cells ⟨o, path'⟩ .unknown)) ∨
      (T .unknown ∧
        (∀ v, s'.cells (inst, path) = some v →
          ∃ t, ValToken p h.R s'.iv v t ∧
            ((abstractStates p (b, 0)).cells ⟨o, path'⟩ t ∨
              t = .unknown)) ∧
        (s'.cells (inst, path) = none →
          (abstractStates p (b, 0)).cells ⟨o, path'⟩ .nil ∨
            (abstractStates p (b, 0)).cells ⟨o, path'⟩ .unknown ∨
            True)) := by
    intro inst path o path' hR hpath w T path₀ hholder hw
    have hiv : s'.iv = s.iv := by rw [← hs']
    rw [hiv] at hpath
    have horigin2 : ∃ T₀, Holder2 p h.R s h.a w T₀ ∧
        ∀ t, T₀ t → T t := by
      cases hholder with
      | env hdefs hok =>
        rename_i v
        by_cases hphi : v ∈ blk.phis
        · obtain ⟨edges, c, hedge, hc, henv, hdefs_c, -, hoper⟩ :=
            hphi_edge v hphi
          have hok_c : operandOK p s.blk c :=
            operandOK_of_regionSame hshape
              (regionSame_symm hregion)
              (hshape.2.1 b v (by
                unfold phisOf
                rw [hblk]
                simpa only [Option.map_some, Option.getD_some]
                  using hphi) c hoper)
          refine ⟨h.a.vals c, ?_, ?_⟩
          · rw [henv]
            exact Holder2.env (hdefs_c.1 hdefs) hok_c
          · intro t ht
            apply henter_le.1
            unfold enterBlock
            rw [hblk]
            simp only [hphi, if_true, hedge, hc]
            rw [← ha_eq_exit]
            exact ht
        · have hok_v : operandOK p s.blk v :=
            operandOK_of_regionSame hshape
              (regionSame_symm hregion)
              (by
                have hblk' : s'.blk = b := by rw [← hs']
                rw [hblk'] at hok
                exact hok)
          refine ⟨h.a.vals v, ?_, ?_⟩
          · rw [henv_nonphi v hphi]
            exact Holder2.env ((hdefs_nonphi v hphi).1 hdefs) hok_v
          · intro t ht
            apply henter_le.1
            unfold enterBlock
            rw [hblk]
            simp only [hphi, if_false]
            rw [← ha_eq_exit]
            exact ht
      | cell hRcc hpathcc hcell =>
        rename_i cc inst₁ path₁
        have hcell' : s.cells (inst₁, path₁) = some w := by
          have hcells : s'.cells = s.cells := by rw [← hs']
          rw [hcells] at hcell
          exact hcell
        have hpathcc' : PathCorr s.iv path₁ cc.path := by
          rw [hiv] at hpathcc
          exact hpathcc
        refine ⟨h.a.cells cc,
          Holder2.cell hRcc hpathcc' hcell', ?_⟩
        intro t ht
        apply henter_le.2.1
        unfold enterBlock
        rw [hblk]
        rw [← ha_eq_exit]
        exact ht
      | frame hf hdefs hok =>
        rename_i f v
        have hf' : f ∈ s.frames := by
          rw [← hs'] at hf
          exact hf
        exact ⟨_, Holder2.frame hf' hdefs hok, fun t ht => ht⟩
      | defer hd hdefs hr =>
        rename_i d v known
        have hd' : d ∈ s.defers := by
          rw [← hs'] at hd
          exact hd
        exact ⟨_, Holder2.defer hd' hdefs hr, fun t ht => ht⟩
      | snap hdefs hm henv hdefs' hr =>
        rename_i m e v env defs known
        have hphi : m ∉ blk.phis :=
          hnotphi_of_op m _ hm (fun edges hcon => by cases hcon)
        have hdefs_old : s.defs m :=
          (hdefs_nonphi m hphi).1 hdefs
        have henv_old : s.env m = .closure e env defs := by
          rw [henv_nonphi m hphi] at henv
          exact henv
        exact ⟨_, Holder2.snap hdefs_old hm henv_old hdefs' hr,
          fun t ht => ht⟩
    obtain ⟨T₀, hholder₀, hsub⟩ := horigin2
    have hcell_mono : ∀ q t, h.a.cells q t →
        (abstractStates p (b, 0)).cells q t := by
      intro q t ht
      apply henter_le.2.1
      unfold enterBlock
      rw [hblk]
      rw [← ha_eq_exit]
      exact ht
    rcases h.alpha.2.2.2.2.2 inst path o path' hR hpath w T₀ path₀
        hholder₀ hw with
      ⟨o', path'', htok, hR₀, hsome, hnone⟩ |
      ⟨hunknown, hsome, hnone⟩
    · refine Or.inl ⟨o', path'', hsub _ htok, hR₀, ?_, ?_⟩
      · intro v hv
        have hv' : s.cells (inst, path) = some v := by
          have hcells : s'.cells = s.cells := by rw [← hs']
          rw [hcells] at hv
          exact hv
        obtain ⟨t, ht, ha⟩ := hsome v hv'
        exact ⟨t, by rw [hiv]; exact ht, hcell_mono _ t ha⟩
      · intro hv
        have hv' : s.cells (inst, path) = none := by
          have hcells : s'.cells = s.cells := by rw [← hs']
          rw [hcells] at hv
          exact hv
        rcases hnone hv' with ha | ha
        · exact Or.inl (hcell_mono _ _ ha)
        · exact Or.inr (hcell_mono _ _ ha)
    · refine Or.inr ⟨hsub _ hunknown, ?_, ?_⟩
      · intro v hv
        have hv' : s.cells (inst, path) = some v := by
          have hcells : s'.cells = s.cells := by rw [← hs']
          rw [hcells] at hv
          exact hv
        obtain ⟨t, ht, ha⟩ := hsome v hv'
        refine ⟨t, by rw [hiv]; exact ht, ?_⟩
        rcases ha with ha | rfl
        · exact Or.inl (hcell_mono _ t ha)
        · exact Or.inr rfl
      · intro hv
        exact Or.inr (Or.inr True.intro)
  refine h.transport (s' := s') (ghost' := h.ghost)
    (a' := abstractStates p (b, 0)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_

  · intro o q hq
    apply henter_le.2.2.1
    unfold enterBlock
    rw [hblk]
    rw [← ha_eq_exit]
    exact hq
  · intro o
    have hheap : s'.heap = s.heap := by rw [← hs']
    unfold LoggedFineObj
    rw [hheap]
  · rw [← hs']
  · left
    have hblk' : s'.blk = b := by rw [← hs']
    have hidx' : s'.idx = 0 := by rw [← hs']
    rw [hblk', hidx']
  · left
    have hblk' : s'.blk = b := by rw [← hs']
    have hidx' : s'.idx = 0 := by rw [← hs']
    rw [hblk', hidx']
    exact AState.le_refl _
  · exact closed_abstractStates p (b, 0)
  · constructor
    · have hblk' : s'.blk = b := by rw [← hs']
      rw [hblk']
      exact hb_len
    · have hblk' : s'.blk = b := by rw [← hs']
      have hidx' : s'.idx = 0 := by rw [← hs']
      rw [hblk', hidx']
      exact Nat.zero_le _
  · exact hrootRel'
  · exact hdefsOperandOK'
  · exact hdefsShape'
  · exact hdefsOrigin'
  · exact hsnap'
  · exact hdefer'
  · intro f hf
    have hf' : f ∈ s.frames := by
      rw [← hs'] at hf
      exact hf
    have hiv : s'.iv = s.iv := by rw [← hs']
    rw [hiv]
    exact h.frameVals f hf'
  · exact hframePersist'
  · intro f hf
    have hf' : f ∈ s.frames := by
      rw [← hs'] at hf
      exact hf
    exact h.frameOriginValid f hf'
  · intro f rest hframes
    have hframes' : s.frames = f :: rest := by
      rw [← hs'] at hframes
      exact hframes
    have hsbody := h.topBody f rest hframes'
    have hblk' : s'.blk = b := by rw [← hs']
    rw [hblk']
    rcases hregion with ⟨hclo, -⟩ | ⟨e, he, hsbody', hbbody⟩
    · rw [bodyBlocks_clo hsbody] at hclo
      cases hclo
    · have hee : e = f.origin.entry :=
        hshape.2.2.2.2.2.2.2.2.2.2.1 s.blk e f.origin.entry he
          (h.frameOriginValid f (by
            rw [hframes']
            exact List.mem_cons_self)).1 hsbody' hsbody
      rw [← hee]
      exact hbbody
  · intro f g rest hframes
    have hframes' : s.frames = f :: g :: rest := by
      rw [← hs'] at hframes
      exact hframes
    exact h.stackBody f g rest hframes'
  · intro pt hpt
    apply Before.enter hwf hsucc hidxlen
    · rw [← hs']
    · rw [← hs']
    · rw [← hs']
    · exact h.execBefore pt hpt
  · exact h.allocExec
  · exact h.latestRel
  · intro r x hchain hstrong hdefs o henv
    obtain ⟨ei, recv, fresh, hop⟩ := chainOrigin_call hchain
    have hphi : r ∉ blk.phis :=
      hnotphi_of_op r _ hop (fun edges hcon => by cases hcon)
    exact h.chainLatest r x hchain hstrong
      ((hdefs_nonphi r hphi).1 hdefs) o
      (by rw [henv_nonphi r hphi] at henv; exact henv)
  · exact hprovAll'
  · intro hframes
    have hframes' : s.frames = [] := by
      rw [← hs'] at hframes
      exact hframes
    have hclo := h.funcRegion hframes'
    have hblk' : s'.blk = b := by rw [← hs']
    rw [hblk']
    rcases hregion with ⟨-, hclo'⟩ | ⟨e, he, hsbody, -⟩
    · exact hclo'
    · rw [bodyBlocks_clo hsbody] at hclo
      cases hclo
  · intro f hframes
    have hframes' : s.frames = [f] := by
      rw [← hs'] at hframes
      exact hframes
    exact h.frameRegion f hframes'
  · exact hrootHolderDefs'
  · intro w T' hholder
    obtain ⟨T, hholder₀, hsub, htok, hreach, hprov, hprov2⟩ :=
      horigin w T' hholder
    exact ⟨Or.inl ⟨T, hholder₀, hsub, htok⟩, hreach, hprov, hprov2⟩
  · exact halphaVals'
  · exact halphaDefs'
  · exact halphaAddress'
  · exact halphaRoot'
  · exact halphaCells'
  · intro w T hholder a₁ hkind
    constructor
    · intro v _ _ _ o _
      have hblk' : s'.blk = b := by rw [← hs']
      have hidx' : s'.idx = 0 := by rw [← hs']
      rw [hblk', hidx']
      exact hprovAll' o
    · intro c inst path _ _ _ _ o _
      have hblk' : s'.blk = b := by rw [← hs']
      have hidx' : s'.idx = 0 := by rw [← hs']
      rw [hblk', hidx']
      exact hprovAll' o
  · intro _ v hdefs hok except hsil o bobj henv htok hval
    have hblk' : s'.blk = b := by rw [← hs']
    have hidx' : s'.idx = 0 := by rw [← hs']
    rw [hblk', hidx'] at hsil htok
    have hholder' : Holder p h.R s' (abstractStates p (b, 0))
        (s'.env v) ((abstractStates p (b, 0)).vals v) :=
      Holder.env hdefs hok
    obtain ⟨T, hholder, hsub, htokexists, -, -, -⟩ :=
      horigin _ _ hholder'
    have hle : ∀ o q, h.a.prov o q →
        (abstractStates p (b, 0)).prov o q := by
      intro o q hq
      apply henter_le.2.2.1
      unfold enterBlock
      rw [hblk]
      rw [← ha_eq_exit]
      exact hq
    have hiv : s'.iv = s.iv := by rw [← hs']
    rw [hiv] at hval
    rcases h.holderFine_of_le hle
        (fun w T hholder except hsil o htok =>
          h.provTokens w T hholder _
            (Or.inr (Or.inl ⟨except, hsil⟩)) o htok)
        hholder hsub htokexists hsil henv htok hval with
      hfine | hexc
    · refine Or.inl ?_
      unfold LoggedFineObj at hfine ⊢
      have hheap : s'.heap = s.heap := by rw [← hs']
      rw [hheap]
      exact hfine
    · exact Or.inr hexc
  · intro _ v hdefs hok except hsil hnotsil o henv hval hstrong
    have hblk' : s'.blk = b := by rw [← hs']
    have hidx' : s'.idx = 0 := by rw [← hs']
    rw [hblk', hidx'] at hsil
    have hholder' : Holder p h.R s' (abstractStates p (b, 0))
        (s'.env v) ((abstractStates p (b, 0)).vals v) :=
      Holder.env hdefs hok
    obtain ⟨T, hholder, hsub, htokexists, -, -, -⟩ :=
      horigin _ _ hholder'
    have hle : ∀ o q, h.a.prov o q →
        (abstractStates p (b, 0)).prov o q := by
      intro o q hq
      apply henter_le.2.2.1
      unfold enterBlock
      rw [hblk]
      rw [← ha_eq_exit]
      exact hq
    have hiv : s'.iv = s.iv := by rw [← hs']
    rw [hiv] at hval
    rcases h.exceptionLatest_of_le hle
        (fun w T hholder except hsil o htok =>
          h.provTokens w T hholder _
            (Or.inr (Or.inl ⟨except, hsil⟩)) o htok)
        hholder hsub htokexists hsil hnotsil henv hval hstrong with
      hfine | hexc | hunk | hprov_unknown
    · refine Or.inl ?_
      unfold LoggedFineObj at hfine ⊢
      have hheap : s'.heap = s.heap := by rw [← hs']
      rw [hheap]
      exact hfine
    · obtain ⟨y, rfl, hlatest, hepoch⟩ := hexc
      refine Or.inr (Or.inl ⟨y, rfl, hlatest, fun e he => ?_⟩)
      obtain ⟨hinst, halloc, -⟩ := hepoch e he
      exact ⟨hinst, halloc, hholder'.place⟩
    · exact Or.inr (Or.inr (Or.inl hunk))
    · exact Or.inr (Or.inr (Or.inr hprov_unknown))
  · intro _
    have hblk' : s'.blk = b := by rw [← hs']
    have hidx' : s'.idx = 0 := by rw [← hs']
    rw [hblk', hidx']
    exact ⟨fun v hv => ⟨halphaVals' v hv, halphaDefs' v hv⟩,
      hprovAll'⟩
  · intro w T' hholder
    exact horigin2 w T' hholder
  · intro inst path o path' hR hpath
    have hiv : s'.iv = s.iv := by rw [← hs']
    rw [hiv] at hpath
    obtain ⟨hsome, hnone⟩ := h.alphaCellsToken inst path o path'
      hR hpath
    refine ⟨fun w hw => ?_, fun hw => ?_⟩
    · have hw' : s.cells (inst, path) = some w := by
        have hcells : s'.cells = s.cells := by rw [← hs']
        rw [hcells] at hw
        exact hw
      obtain ⟨t, ht, ha⟩ := hsome w hw'
      refine ⟨t, by rw [hiv]; exact ht, ?_⟩
      apply henter_le.2.1
      unfold enterBlock
      rw [hblk, ← ha_eq_exit]
      exact ha
    · have hw' : s.cells (inst, path) = none := by
        have hcells : s'.cells = s.cells := by rw [← hs']
        rw [hcells] at hw
        exact hw
      rcases hnone hw' with ha | ha
      · refine Or.inl ?_
        apply henter_le.2.1
        unfold enterBlock
        rw [hblk, ← ha_eq_exit]
        exact ha
      · refine Or.inr ?_
        apply henter_le.2.1
        unfold enterBlock
        rw [hblk, ← ha_eq_exit]
        exact ha
  · intro w T' except o hholder hsil hnotsil hw hval hstrong
    intro hexc
    obtain ⟨x, rfl, hlatest, hepoch⟩ := hexc
    refine Or.inr ⟨x, rfl, hlatest, fun e he => ?_⟩
    obtain ⟨hinst, halloc, -⟩ := hepoch e he
    exact ⟨hinst, halloc, hholder.place⟩
  · intro w T' except o hholder hsil hnotsil hw hval hstrong
    intro hexc
    obtain ⟨x, rfl, hlatest, hepoch⟩ := hexc
    refine Or.inr ⟨x, rfl, hlatest, fun e he => ?_⟩
    obtain ⟨hinst, halloc, -⟩ := hepoch e he
    exact ⟨hinst, halloc, hholder.place⟩



/-- A sequential step whose heap and relation the caller discharges
transports: the common fields are the transfer's persistence, the
frame value an instruction redefines standing after it, and the
holders that are not the new value or a cell. -/
theorem Inv.transport_sequential {p : Prog} (hwf : p.wf = true)
    (hshape : Shape p) {s s' : CState} (h : Inv p s)
    {x : Nat} {ghost' : Ghost}
    (hx : (instrsOf p s.blk)[s.idx]? = some x)
    (hblk' : s'.blk = s.blk) (hidx' : s'.idx = s.idx + 1)
    (hiv' : s'.iv = s.iv) (hframes' : s'.frames = s.frames)
    (hdeferShape : ∀ d ∈ s'.defers, ∃ m : Nat,
      p.ops[m]? = some (Op.mkClosure d.1) ∧
      (∃ b i x : Nat, (instrsOf p b)[i]? = some x ∧
        p.ops[x]? = some (Op.deferFn d.1)) ∧
      ∀ v, d.2.2 v → capturedBy p d.1 v = true ∧
        ∃ known inst, p.ops[v]? = some (.root known) ∧
          d.2.1 v = .addr inst [] ∧ h.R inst (rootObj v known))
    (hdefer_origin : ∀ d ∈ s'.defers, d ∈ s.defers ∨
      ∃ m, m ≠ x ∧ p.ops[m]? = some (Op.mkClosure d.1) ∧
        s.defs m ∧ s.env m = .closure d.1 d.2.1 d.2.2)
    (hdefs_old : ∀ v, s.defs v → s'.defs v)
    (hdefs_new : ∀ v, s'.defs v → s.defs v ∨ v = x ∨
      ∃ param arg, p.ops[x]? = some (.litCall param arg) ∧
        v = param)
    (henv_ne : ∀ v, v ≠ x →
      (∀ param arg, p.ops[x]? = some (.litCall param arg) →
        v ≠ param) → s'.env v = s.env v)
    (hle : ∀ o q, h.a.prov o q →
      (abstractStates p (s.blk, s.idx + 1)).prov o q)
    (hheap : ∀ o, LoggedFineObj s' o ↔ LoggedFineObj s o)
    (hprovAll : ∀ o, ∃ q,
      (abstractStates p (s.blk, s.idx + 1)).prov o q)
    (hsnap : ∀ m e, p.ops[m]? = some (Op.mkClosure e) → s'.defs m →
      ∃ env defs, s'.env m = .closure e env defs ∧
        ∀ v, defs v → capturedBy p e v = true ∧ s'.defs v ∧
          ∃ known inst, p.ops[v]? = some (.root known) ∧
            env v = .addr inst [] ∧ h.R inst (rootObj v known))
    (hdefsShape_x : s'.defs x →
      (∀ b k, p.ops[x]? ≠ some (.fieldAddr b k)) ∧
      ∀ b ix, p.ops[x]? ≠ some (.indexAddr b ix))
    (hrootRel : ∀ r known inst, p.ops[r]? = some (.root known) →
      s'.defs r → s'.env r = .addr inst [] →
      h.R inst (rootObj r known))
    (halphaVals_new : ∀ v, v = x ∨
        (∃ param arg, p.ops[x]? = some (.litCall param arg) ∧
          v = param) →
      s'.defs v → ∃ t, ValToken p h.R s'.iv (s'.env v) t ∧
        (abstractStates p (s.blk, s.idx + 1)).vals v t)
    (halphaDefs_new : ∀ v, v = x ∨
        (∃ param arg, p.ops[x]? = some (.litCall param arg) ∧
          v = param) →
      (abstractStates p (s.blk, s.idx + 1)).defs v)
    (horigin_new : ∀ w T, Holder p h.R s'
        (abstractStates p (s.blk, s.idx + 1)) w T →
        (∃ v, (v = x ∨ ∃ param arg,
            p.ops[x]? = some (.litCall param arg) ∧ v = param) ∧
          s'.defs v ∧ w = s'.env v ∧
          T = (abstractStates p (s.blk, s.idx + 1)).vals v) ∨
        (∃ m e env defs v known, m = x ∧ s'.defs m ∧
          p.ops[m]? = some (Op.mkClosure e) ∧
          s'.env m = .closure e env defs ∧ defs v ∧
          p.ops[v]? = some (.root known) ∧ w = env v ∧
          T = (abstractStates p (e, 0)).vals v) ∨
        (∃ c inst path, T =
            (abstractStates p (s.blk, s.idx + 1)).cells c ∧
          h.R inst c.obj ∧ PathCorr s'.iv path c.path ∧
          s'.cells (inst, path) = some w ∧
          LoadableCell p h.R s' inst c) →
        (∃ T₀, Holder p h.R s h.a w T₀ ∧ (∀ t, T₀ t → T t) ∧
          ∃ tok, T₀ tok ∧ ValToken p h.R s.iv w tok) ∨
        HolderDirect p h.R s'
          (abstractStates p (s.blk, s.idx + 1)) ghost' w T)
    (horigin_new2 : ∀ w T, Holder2 p h.R s'
        (abstractStates p (s.blk, s.idx + 1)) w T →
        (∃ v, (v = x ∨ ∃ param arg,
            p.ops[x]? = some (.litCall param arg) ∧ v = param) ∧
          s'.defs v ∧ w = s'.env v ∧
          T = (abstractStates p (s.blk, s.idx + 1)).vals v) ∨
        (∃ m e env defs v known, m = x ∧ s'.defs m ∧
          p.ops[m]? = some (Op.mkClosure e) ∧
          s'.env m = .closure e env defs ∧ defs v ∧
          p.ops[v]? = some (.root known) ∧ w = env v ∧
          T = (abstractStates p (e, 0)).vals v) ∨
        (∃ c inst path, T =
            (abstractStates p (s.blk, s.idx + 1)).cells c ∧
          h.R inst c.obj ∧ PathCorr s'.iv path c.path ∧
          s'.cells (inst, path) = some w) →
        (∃ T₀, Holder2 p h.R s h.a w T₀ ∧ (∀ t, T₀ t → T t) ∧
          ∃ tok, T₀ tok ∧ ValToken p h.R s.iv w tok) ∨
        HolderDirect p h.R s'
          (abstractStates p (s.blk, s.idx + 1)) ghost' w T)
    (halphaAddress : ∀ w T, Holder p h.R s'
        (abstractStates p (s.blk, s.idx + 1)) w T → AddressOnly T →
        ∀ inst path, w = .addr inst path →
        ∃ o path', T (.addr ⟨o, path'⟩) ∧
          ValToken p h.R s'.iv w (.addr ⟨o, path'⟩) ∧
          (∀ v, s'.cells (inst, path) = some v →
            ∃ t, ValToken p h.R s'.iv v t ∧
              (abstractStates p (s.blk, s.idx + 1)).cells
                ⟨o, path'⟩ t) ∧
          (s'.cells (inst, path) = none →
            (abstractStates p (s.blk, s.idx + 1)).cells
                ⟨o, path'⟩ .nil ∨
              (abstractStates p (s.blk, s.idx + 1)).cells
                ⟨o, path'⟩ .unknown))
    (halphaRoot : ∀ r known inst, p.ops[r]? = some (.root known) →
      s'.defs r → s'.env r = .addr inst [] →
      h.R inst (rootObj r known) →
      ∀ path path', PathCorr s'.iv path path' →
      (∀ v, s'.cells (inst, path) = some v →
        ∃ t, ValToken p h.R s'.iv v t ∧
          (abstractStates p (s.blk, s.idx + 1)).cells
            ⟨rootObj r known, path'⟩ t) ∧
      (s'.cells (inst, path) = none →
        (abstractStates p (s.blk, s.idx + 1)).cells
            ⟨rootObj r known, path'⟩ .nil ∨
          (abstractStates p (s.blk, s.idx + 1)).cells
            ⟨rootObj r known, path'⟩ .unknown))
    (halphaCells : ∀ inst path o path', h.R inst o →
      PathCorr s'.iv path path' →
      ∀ w T path₀, Holder2 p h.R s'
        (abstractStates p (s.blk, s.idx + 1)) w T →
        w = .addr inst path₀ →
      (∃ o' path'', T (.addr ⟨o', path''⟩) ∧ h.R inst o' ∧
        (∀ v, s'.cells (inst, path) = some v →
          ∃ t, ValToken p h.R s'.iv v t ∧
            (abstractStates p (s.blk, s.idx + 1)).cells
              ⟨o, path'⟩ t) ∧
        (s'.cells (inst, path) = none →
          (abstractStates p (s.blk, s.idx + 1)).cells
              ⟨o, path'⟩ .nil ∨
            (abstractStates p (s.blk, s.idx + 1)).cells
              ⟨o, path'⟩ .unknown)) ∨
      (T .unknown ∧
        (∀ v, s'.cells (inst, path) = some v →
          ∃ t, ValToken p h.R s'.iv v t ∧
            ((abstractStates p (s.blk, s.idx + 1)).cells
                ⟨o, path'⟩ t ∨ t = .unknown)) ∧
        (s'.cells (inst, path) = none →
          (abstractStates p (s.blk, s.idx + 1)).cells
              ⟨o, path'⟩ .nil ∨
            (abstractStates p (s.blk, s.idx + 1)).cells
              ⟨o, path'⟩ .unknown ∨ True)))
    (halphaCellsToken : ∀ inst path o path', h.R inst o →
      PathCorr s'.iv path path' →
      (∀ w, s'.cells (inst, path) = some w →
        ∃ t, ValToken p h.R s'.iv w t ∧
          (abstractStates p (s.blk, s.idx + 1)).cells ⟨o, path'⟩ t) ∧
      (s'.cells (inst, path) = none →
        (abstractStates p (s.blk, s.idx + 1)).cells ⟨o, path'⟩ .nil ∨
        (abstractStates p (s.blk, s.idx + 1)).cells ⟨o, path'⟩
          .unknown))
    (hexecBefore : ∀ pt, ghost'.exec pt → Before p pt s')
    (hallocExec : ∀ x inst, h.R inst (.site x) →
      ∃ pt, ghost'.exec pt ∧ (instrsOf p pt.1)[pt.2]? = some x)
    (hlatestRel : ∀ x inst, ghost'.latest x = some inst →
      h.R inst (.site x))
    (hchainLatest : ∀ r x, chainOrigin p p.ops.length r = some x →
      strongObject p x = true → s'.defs r →
      ∀ o, s'.env r = .obj o → ghost'.latest x = some o)
    (hexceptionGhost : ∀ w T' except o,
      Holder p h.R s' (abstractStates p (s.blk, s.idx + 1)) w T' →
      SilentExcept (abstractStates p (s.blk, s.idx + 1)) T' except →
      ¬ TokenSilent (abstractStates p (s.blk, s.idx + 1))
        (.obj except) →
      w = .obj o →
      ValToken p h.R s'.iv w (.obj except) → StrongAObj p except →
      (∃ x, except = .site x ∧ h.ghost.latest x = some o ∧
        ∀ e, (∃ b ∈ bodyBlocks p e, x ∈ instrsOf p b) →
          h.ghost.instEpoch o = h.ghost.allocEpoch x ∧
          h.ghost.allocEpoch x ≤ h.ghost.epoch e ∧
          HolderPlace p h.R s w) →
      LoggedFineObj s' o ∨
      (∃ x, except = .site x ∧ ghost'.latest x = some o ∧
        ∀ e, (∃ b ∈ bodyBlocks p e, x ∈ instrsOf p b) →
          ghost'.instEpoch o = ghost'.allocEpoch x ∧
          ghost'.allocEpoch x ≤ ghost'.epoch e ∧
          HolderPlace p h.R s' w))
    (hexceptionGhost2 : ∀ w T' except o,
      Holder2 p h.R s' (abstractStates p (s.blk, s.idx + 1)) w T' →
      SilentExcept (abstractStates p (s.blk, s.idx + 1)) T' except →
      ¬ TokenSilent (abstractStates p (s.blk, s.idx + 1))
        (.obj except) →
      w = .obj o →
      ValToken p h.R s'.iv w (.obj except) → StrongAObj p except →
      (∃ x, except = .site x ∧ h.ghost.latest x = some o ∧
        ∀ e, (∃ b ∈ bodyBlocks p e, x ∈ instrsOf p b) →
          h.ghost.instEpoch o = h.ghost.allocEpoch x ∧
          h.ghost.allocEpoch x ≤ h.ghost.epoch e ∧
          HolderPlace p h.R s w) →
      LoggedFineObj s' o ∨
      (∃ x, except = .site x ∧ ghost'.latest x = some o ∧
        ∀ e, (∃ b ∈ bodyBlocks p e, x ∈ instrsOf p b) →
          ghost'.instEpoch o = ghost'.allocEpoch x ∧
          ghost'.allocEpoch x ≤ ghost'.epoch e ∧
          HolderPlace p h.R s' w)) :
    ∃ h' : Inv p s', h'.R = h.R ∧ h'.ghost = ghost' ∧
      h'.a = abstractStates p (s.blk, s.idx + 1) := by
  have ha_eq : h.a = abstractStates p (s.blk, s.idx) := by
    rcases h.alphaPoint with heq | ⟨hnone, -, -, -, -⟩
    · exact heq
    · rw [hx] at hnone
      cases hnone
  have hframePersist' : ∀ f ∈ s'.frames, ∀ v, f.defs v →
      (abstractStates p (s.blk, s.idx + 1)).defs v ∧
      ∀ t, (abstractStates p (f.blk, f.idx)).vals v t →
        (abstractStates p (s.blk, s.idx + 1)).vals v t := by
    intro f hf v hv
    have hf' : f ∈ s.frames := hframes' ▸ hf
    obtain ⟨hdefs_a, hvals_a⟩ := h.framePersist f hf' v hv
    constructor
    · by_cases hvx : v = x
      · subst hvx
        exact halphaDefs_new v (Or.inl rfl)
      · by_cases hvparam : ∃ param arg,
            p.ops[x]? = some (.litCall param arg) ∧ v = param
        · exact halphaDefs_new v (Or.inr hvparam)
        · apply sequential_defs_le_abstractStates hx
          apply transfer_defs_of
          rw [← ha_eq]
          exact hdefs_a
    · intro t ht
      by_cases hvx : v = x
      · subst hvx
        exact (ValSupport.of_abstract hwf ht).instr_vals_after
          hwf hshape hx
      · by_cases hvparam : ∃ param arg,
            p.ops[x]? = some (.litCall param arg) ∧ v = param
        · obtain ⟨param, arg, hlit, hvparam⟩ := hvparam
          subst hvparam
          obtain ⟨g, rest, hframes⟩ : ∃ g rest,
              s.frames = g :: rest := by
            cases hfr : s.frames with
            | nil => rw [hfr] at hf'; cases hf'
            | cons g rest => exact ⟨g, rest, rfl⟩
          have hsbody := h.topBody g rest hframes
          have hclo : p.cloOf s.blk = true := bodyBlocks_clo hsbody
          have hnot := (hshape.2.2.2.2.2.2.1 s.blk x hclo
            (List.mem_of_getElem? hx)).1 v arg
          exact absurd hlit hnot
        · apply sequential_vals_le_abstractStates hx
          rw [transfer_vals_ne hvx (fun param arg hlit hvparam' =>
            hvparam ⟨param, arg, hlit, hvparam'⟩)]
          rw [← ha_eq]
          exact hvals_a t ht
  have hrootHolderDefs' : ∀ r known,
      p.ops[r]? = some (.root known) →
      (∃ inst, (s'.defs r ∧ s'.env r = .addr inst []) ∨
        (∃ f ∈ s'.frames, f.defs r ∧ f.env r = .addr inst []) ∨
        (∃ d ∈ s'.defers, d.2.2 r ∧ d.2.1 r = .addr inst []) ∨
        (∃ m e env defs, s'.defs m ∧
          p.ops[m]? = some (Op.mkClosure e) ∧
          s'.env m = .closure e env defs ∧ defs r ∧
          env r = .addr inst [])) →
      (abstractStates p (s.blk, s.idx + 1)).defs r := by
    intro r known hr hsrc
    obtain ⟨inst, hsrc⟩ := hsrc
    rcases hsrc with ⟨hdefs, henv⟩ | hsrc | hsrc | hsrc
    · by_cases hrx : r = x
      · subst hrx
        exact halphaDefs_new r (Or.inl rfl)
      · have hrparam : ∀ param arg,
            p.ops[x]? = some (.litCall param arg) → r ≠ param := by
          intro param arg hlit hrparam
          obtain ⟨args, hparam, -⟩ := Prog.wf_lit hwf hlit
          rw [← hrparam] at hparam
          rw [hr] at hparam
          cases hparam
        apply sequential_defs_le_abstractStates hx
        apply transfer_defs_of
        rw [← ha_eq]
        apply h.rootHolderDefs r known hr
        have hdefs_old : s.defs r := by
          rcases hdefs_new r hdefs with hdefs_old | hrx' |
            hrparam'
          · exact hdefs_old
          · exact absurd hrx' hrx
          · obtain ⟨param, arg, hlit, hcon⟩ := hrparam'
            exact absurd hcon (hrparam param arg hlit)
        exact ⟨inst, Or.inl ⟨hdefs_old,
          by rw [henv_ne r hrx hrparam] at henv; exact henv⟩⟩
    · obtain ⟨f, hf, hdefs, henv⟩ := hsrc
      apply sequential_defs_le_abstractStates hx
      apply transfer_defs_of
      rw [← ha_eq]
      apply h.rootHolderDefs r known hr
      exact ⟨inst, Or.inr (Or.inl ⟨f, hframes' ▸ hf, hdefs, henv⟩)⟩
    · obtain ⟨d, hd, hdefs, henv⟩ := hsrc
      rcases hdefer_origin d hd with hd_old |
        ⟨m, hmx, hm, hdefs_m, henv_m⟩
      · apply sequential_defs_le_abstractStates hx
        apply transfer_defs_of
        rw [← ha_eq]
        apply h.rootHolderDefs r known hr
        exact ⟨inst, Or.inr (Or.inr (Or.inl
          ⟨d, hd_old, hdefs, henv⟩))⟩
      · obtain ⟨env, defs, henv', hshape'⟩ :=
          hsnap m d.1 hm (hdefs_old m hdefs_m)
        have hmparam : ∀ param arg,
            p.ops[x]? = some (.litCall param arg) → m ≠ param := by
          intro param arg hlit hmparam
          obtain ⟨args, hparam, -⟩ := Prog.wf_lit hwf hlit
          rw [← hmparam] at hparam
          rw [hm] at hparam
          cases hparam
        have henv_old : s'.env m = .closure d.1 d.2.1 d.2.2 := by
          rw [henv_ne m hmx hmparam, henv_m]
        rw [henv_old] at henv'
        cases henv'
        obtain ⟨-, hdefs_r, -⟩ := hshape' r hdefs
        by_cases hrx : r = x
        · subst hrx
          exact halphaDefs_new r (Or.inl rfl)
        · by_cases hrparam : ∃ param arg,
              p.ops[x]? = some (.litCall param arg) ∧ r = param
          · exact halphaDefs_new r (Or.inr hrparam)
          · apply sequential_defs_le_abstractStates hx
            apply transfer_defs_of
            rw [← ha_eq]
            apply h.alpha.2.1
            rcases hdefs_new r hdefs_r with hdefs_old | hrx' |
              hrparam'
            · exact hdefs_old
            · exact absurd hrx' hrx
            · exact absurd hrparam' hrparam
    · obtain ⟨m, e, env, defs, hdefs, hm, henv, hdefsr, henvr⟩ :=
        hsrc
      obtain ⟨env', defs', henv', hshape'⟩ := hsnap m e hm hdefs
      rw [henv] at henv'
      cases henv'
      obtain ⟨-, hdefs_r, -⟩ := hshape' r hdefsr
      by_cases hrx : r = x
      · subst hrx
        exact halphaDefs_new r (Or.inl rfl)
      · by_cases hrparam : ∃ param arg,
            p.ops[x]? = some (.litCall param arg) ∧ r = param
        · exact halphaDefs_new r (Or.inr hrparam)
        · apply sequential_defs_le_abstractStates hx
          apply transfer_defs_of
          rw [← ha_eq]
          apply h.alpha.2.1
          rcases hdefs_new r hdefs_r with hdefs_old | hrx' |
            hrparam'
          · exact hdefs_old
          · exact absurd hrx' hrx
          · exact absurd hrparam' hrparam
  have halphaDefs' : ∀ v, s'.defs v →
      (abstractStates p (s.blk, s.idx + 1)).defs v := by
    intro v hv
    rcases hdefs_new v hv with hv_old | hvx | hvparam
    · apply sequential_defs_le_abstractStates hx
      apply transfer_defs_of
      rw [← ha_eq]
      exact h.alpha.2.1 v hv_old
    · exact halphaDefs_new v (Or.inl hvx)
    · exact halphaDefs_new v (Or.inr hvparam)
  have halphaVals' : ∀ v, s'.defs v →
      ∃ t, ValToken p h.R s'.iv (s'.env v) t ∧
        (abstractStates p (s.blk, s.idx + 1)).vals v t := by
    intro v hv
    by_cases hvx : v = x
    · exact halphaVals_new v (Or.inl hvx) hv
    · by_cases hvparam : ∃ param arg,
          p.ops[x]? = some (.litCall param arg) ∧ v = param
      · exact halphaVals_new v (Or.inr hvparam) hv
      · have hv_old : s.defs v := by
          rcases hdefs_new v hv with hv_old | hvx' | hvparam'
          · exact hv_old
          · exact absurd hvx' hvx
          · exact absurd hvparam' hvparam
        obtain ⟨t, ht, ha⟩ := h.alpha.1 v hv_old
        refine ⟨t, ?_, sequential_vals_le_abstractStates hx ?_⟩
        · rw [henv_ne v hvx (fun param arg hlit hvparam' =>
            hvparam ⟨param, arg, hlit, hvparam'⟩), hiv']
          exact ht
        · rw [transfer_vals_ne hvx (fun param arg hlit hvparam' =>
            hvparam ⟨param, arg, hlit, hvparam'⟩), ← ha_eq]
          exact ha
  have hreach' : ∀ w T, Holder p h.R s'
      (abstractStates p (s.blk, s.idx + 1)) w T → ∀ t, T t →
      HolderReachTok p (abstractStates p (s.blk, s.idx + 1)) T t :=
    fun w T hholder t ht => holderReachTok_of_fields hwf
      (closed_abstractStates p (s.blk, s.idx + 1)) halphaDefs'
      hsnap hdeferShape
      hframePersist' hrootHolderDefs' hholder ht
  have horigin : ∀ w T', Holder p h.R s'
      (abstractStates p (s.blk, s.idx + 1)) w T' →
      ((∃ T, Holder p h.R s h.a w T ∧ (∀ t, T t → T' t) ∧
        (∃ tok, T tok ∧ ValToken p h.R s.iv w tok)) ∨
        HolderDirect p h.R s'
          (abstractStates p (s.blk, s.idx + 1)) ghost' w T') ∧
        (∀ a₁ : AState,
          (SilentCapable a₁ T' ∨
            (∃ except, SilentExcept a₁ T' except) ∨
            AddressOnly T') →
          ∀ t, T' t → HolderReachTok p
            (abstractStates p (s.blk, s.idx + 1)) T' t) ∧
        (∀ a₁ : AState,
          (SilentCapable a₁ T' ∨
            (∃ except, SilentExcept a₁ T' except) ∨
            AddressOnly T') →
          ∀ o, T' (.obj o) → ∃ q,
            (abstractStates p (s.blk, s.idx + 1)).prov o q) ∧
        (∀ o bobj, T' (.obj bobj) → w = .obj o →
          ValToken p h.R s'.iv w (.obj bobj) → ∃ q,
            (abstractStates p (s.blk, s.idx + 1)).prov bobj q) := by
    intro w T' hholder
    have hreach : ∀ a₁ : AState,
        (SilentCapable a₁ T' ∨
          (∃ except, SilentExcept a₁ T' except) ∨
          AddressOnly T') →
        ∀ t, T' t → HolderReachTok p
          (abstractStates p (s.blk, s.idx + 1)) T' t :=
      fun a₁ _ t ht => hreach' w T' hholder t ht
    have hprov : ∀ a₁ : AState,
        (SilentCapable a₁ T' ∨
          (∃ except, SilentExcept a₁ T' except) ∨
          AddressOnly T') →
        ∀ o, T' (.obj o) → ∃ q,
          (abstractStates p (s.blk, s.idx + 1)).prov o q :=
      fun a₁ _ o _ => hprovAll o
    have hprov2 : ∀ o bobj, T' (.obj bobj) → w = .obj o →
        ValToken p h.R s'.iv w (.obj bobj) → ∃ q,
          (abstractStates p (s.blk, s.idx + 1)).prov bobj q :=
      fun o bobj _ _ _ => hprovAll bobj
    cases hholder with
    | env hdefs hok =>
      rename_i v
      by_cases hvnew : v = x ∨ ∃ param arg,
          p.ops[x]? = some (.litCall param arg) ∧ v = param
      · obtain hor :=
          horigin_new _ _ (Holder.env hdefs hok)
            (Or.inl ⟨v, hvnew, hdefs, rfl, rfl⟩)
        exact ⟨hor, hreach, hprov, hprov2⟩
      · have hvx : v ≠ x := fun hcon => hvnew (Or.inl hcon)
        have hvparam : ∀ param arg,
            p.ops[x]? = some (.litCall param arg) → v ≠ param :=
          fun param arg hlit hcon =>
            hvnew (Or.inr ⟨param, arg, hlit, hcon⟩)
        have hv_old : s.defs v := by
          rcases hdefs_new v hdefs with hv_old | hvx' | hvparam'
          · exact hv_old
          · exact absurd hvx' hvx
          · obtain ⟨param, arg, hlit, hcon⟩ := hvparam'
            exact absurd hcon (hvparam param arg hlit)
        have hok_old : operandOK p s.blk v := hblk' ▸ hok
        refine ⟨Or.inl ⟨h.a.vals v, ?_, ?_, ?_⟩, hreach, hprov, hprov2⟩
        · rw [henv_ne v hvx hvparam]
          exact Holder.env hv_old hok_old
        · intro t ht
          apply sequential_vals_le_abstractStates hx
          rw [transfer_vals_ne hvx hvparam, ← ha_eq]
          exact ht
        · obtain ⟨tok, ht, ha⟩ := h.alpha.1 v hv_old
          exact ⟨tok, ha, by rw [henv_ne v hvx hvparam]; exact ht⟩
    | cell hR hpath hcell hload =>
      rename_i cc inst path
      obtain hor :=
        horigin_new _ _ (Holder.cell hR hpath hcell hload)
          (Or.inr (Or.inr ⟨cc, inst, path, rfl, hR, hpath, hcell, hload⟩))
      exact ⟨hor, hreach, hprov, hprov2⟩
    | frame hf hdefs hok =>
      rename_i f v
      have hf' : f ∈ s.frames := hframes' ▸ hf
      refine ⟨Or.inl ⟨_, Holder.frame hf' hdefs hok, fun t ht => ht, ?_⟩, hreach, hprov, hprov2⟩
      exact h.holder_token_exists (Holder.frame hf' hdefs hok)
    | defer hd hdefs hr =>
      rename_i d v known
      rcases hdefer_origin d hd with hd_old |
        ⟨m, hmx, hm, hdefs_m, henv_m⟩
      · refine ⟨Or.inl ⟨_, Holder.defer hd_old hdefs hr,
          fun t ht => ht, ?_⟩, hreach, hprov, hprov2⟩
        exact h.holder_token_exists (Holder.defer hd_old hdefs hr)
      · refine ⟨Or.inl ⟨_, Holder.snap hdefs_m hm henv_m hdefs hr,
          fun t ht => ht, ?_⟩, hreach, hprov, hprov2⟩
        exact h.holder_token_exists
          (Holder.snap hdefs_m hm henv_m hdefs hr)
    | snap hdefs hm henv hdefs' hr =>
      rename_i m e v env defs known
      by_cases hmx : m = x
      · obtain hor :=
          horigin_new _ _
            (Holder.snap hdefs hm henv hdefs' hr)
            (Or.inr (Or.inl ⟨m, e, env, defs, v, known, hmx,
              hdefs, hm, henv, hdefs', hr, rfl, rfl⟩))
        exact ⟨hor, hreach, hprov, hprov2⟩
      · have hmparam : ∀ param arg,
            p.ops[x]? = some (.litCall param arg) → m ≠ param := by
          intro param arg hlit hmparam
          obtain ⟨args, hparam, -⟩ := Prog.wf_lit hwf hlit
          rw [← hmparam] at hparam
          rw [hm] at hparam
          cases hparam
        have hdefs_old : s.defs m := by
          rcases hdefs_new m hdefs with hdefs_old | hmx' |
            hmparam'
          · exact hdefs_old
          · exact absurd hmx' hmx
          · obtain ⟨param, arg, hlit, hcon⟩ := hmparam'
            exact absurd hcon (hmparam param arg hlit)
        have henv_old : s.env m = .closure e env defs := by
          rw [henv_ne m hmx hmparam] at henv
          exact henv
        refine ⟨Or.inl ⟨_, Holder.snap hdefs_old hm henv_old hdefs' hr,
          fun t ht => ht, ?_⟩, hreach, hprov, hprov2⟩
        exact h.holder_token_exists
          (Holder.snap hdefs_old hm henv_old hdefs' hr)
  have horigin2 : ∀ w T', Holder2 p h.R s'
      (abstractStates p (s.blk, s.idx + 1)) w T' →
      (∃ T, Holder2 p h.R s h.a w T ∧ (∀ t, T t → T' t) ∧
        (∃ tok, T tok ∧ ValToken p h.R s.iv w tok)) ∨
        HolderDirect p h.R s'
          (abstractStates p (s.blk, s.idx + 1)) ghost' w T' := by
    intro w T' hholder
    cases hholder with
    | env hdefs hok =>
      rename_i v
      by_cases hvnew : v = x ∨ ∃ param arg,
          p.ops[x]? = some (.litCall param arg) ∧ v = param
      · obtain hor :=
          horigin_new2 _ _ (Holder2.env hdefs hok)
            (Or.inl ⟨v, hvnew, hdefs, rfl, rfl⟩)
        exact hor
      · have hvx : v ≠ x := fun hcon => hvnew (Or.inl hcon)
        have hvparam : ∀ param arg,
            p.ops[x]? = some (.litCall param arg) → v ≠ param :=
          fun param arg hlit hcon =>
            hvnew (Or.inr ⟨param, arg, hlit, hcon⟩)
        have hv_old : s.defs v := by
          rcases hdefs_new v hdefs with hv_old | hvx' | hvparam'
          · exact hv_old
          · exact absurd hvx' hvx
          · obtain ⟨param, arg, hlit, hcon⟩ := hvparam'
            exact absurd hcon (hvparam param arg hlit)
        have hok_old : operandOK p s.blk v := hblk' ▸ hok
        refine Or.inl ⟨h.a.vals v, ?_, ?_, ?_⟩
        · rw [henv_ne v hvx hvparam]
          exact Holder2.env hv_old hok_old
        · intro t ht
          apply sequential_vals_le_abstractStates hx
          rw [transfer_vals_ne hvx hvparam, ← ha_eq]
          exact ht
        · obtain ⟨tok, ht, ha⟩ := h.alpha.1 v hv_old
          exact ⟨tok, ha, by rw [henv_ne v hvx hvparam]; exact ht⟩
    | cell hR hpath hcell =>
      rename_i cc inst path
      obtain hor :=
        horigin_new2 _ _ (Holder2.cell hR hpath hcell)
          (Or.inr (Or.inr ⟨cc, inst, path, rfl, hR, hpath, hcell⟩))
      exact hor
    | frame hf hdefs hok =>
      rename_i f v
      have hf' : f ∈ s.frames := hframes' ▸ hf
      refine Or.inl ⟨_, Holder2.frame hf' hdefs hok, fun t ht => ht, ?_⟩
      exact h.holder2_token_exists (Holder2.frame hf' hdefs hok)
    | defer hd hdefs hr =>
      rename_i d v known
      rcases hdefer_origin d hd with hd_old |
        ⟨m, hmx, hm, hdefs_m, henv_m⟩
      · refine Or.inl ⟨_, Holder2.defer hd_old hdefs hr,
          fun t ht => ht, ?_⟩
        exact h.holder2_token_exists (Holder2.defer hd_old hdefs hr)
      · refine Or.inl ⟨_, Holder2.snap hdefs_m hm henv_m hdefs hr,
          fun t ht => ht, ?_⟩
        exact h.holder2_token_exists
          (Holder2.snap hdefs_m hm henv_m hdefs hr)
    | snap hdefs hm henv hdefs' hr =>
      rename_i m e v env defs known
      by_cases hmx : m = x
      · obtain hor :=
          horigin_new2 _ _
            (Holder2.snap hdefs hm henv hdefs' hr)
            (Or.inr (Or.inl ⟨m, e, env, defs, v, known, hmx,
              hdefs, hm, henv, hdefs', hr, rfl, rfl⟩))
        exact hor
      · have hmparam : ∀ param arg,
            p.ops[x]? = some (.litCall param arg) → m ≠ param := by
          intro param arg hlit hmparam
          obtain ⟨args, hparam, -⟩ := Prog.wf_lit hwf hlit
          rw [← hmparam] at hparam
          rw [hm] at hparam
          cases hparam
        have hdefs_old : s.defs m := by
          rcases hdefs_new m hdefs with hdefs_old | hmx' |
            hmparam'
          · exact hdefs_old
          · exact absurd hmx' hmx
          · obtain ⟨param, arg, hlit, hcon⟩ := hmparam'
            exact absurd hcon (hmparam param arg hlit)
        have henv_old : s.env m = .closure e env defs := by
          rw [henv_ne m hmx hmparam] at henv
          exact henv
        refine Or.inl ⟨_, Holder2.snap hdefs_old hm henv_old hdefs' hr,
          fun t ht => ht, ?_⟩
        exact h.holder2_token_exists
          (Holder2.snap hdefs_old hm henv_old hdefs' hr)
  refine h.transport (s' := s') (ghost' := ghost')
    (a' := abstractStates p (s.blk, s.idx + 1))
    hle hheap hiv' ?_ ?_ ?_ ?_ hrootRel ?_ ?_ ?_ hsnap ?_ ?_
    hframePersist' ?_ ?_ ?_ ?_ hallocExec hlatestRel hchainLatest
    hprovAll ?_ ?_ hrootHolderDefs' horigin halphaVals' halphaDefs'
    halphaAddress halphaRoot halphaCells ?_ ?_ ?_ ?_ horigin2 halphaCellsToken hexceptionGhost hexceptionGhost2
  · left
    rw [hblk', hidx']
  · left
    rw [hblk', hidx']
    exact AState.le_refl _
  · exact closed_abstractStates p (s.blk, s.idx + 1)
  · constructor
    · rw [hblk']
      exact h.pointValid.1
    · rw [hblk', hidx']
      have hlt : s.idx < (instrsOf p s.blk).length :=
        (List.getElem?_eq_some_iff.1 hx).1
      omega
  · intro v hv
    rw [hblk']
    by_cases hvx : v = x
    · subst hvx
      exact operandOK_of_mem_instr hshape h.pointValid.1
        (List.mem_of_getElem? hx)
    · by_cases hvparam : ∃ param arg,
          p.ops[x]? = some (.litCall param arg) ∧ v = param
      · obtain ⟨param, arg, hlit, rfl⟩ := hvparam
        obtain ⟨args, hparam, -⟩ := Prog.wf_lit hwf hlit
        exact operandOK_derived (by
          unfold isDerivedOp
          simp only [hparam])
      · have hv_old : s.defs v := by
          rcases hdefs_new v hv with hv_old | hvx' | hvparam'
          · exact hv_old
          · exact absurd hvx' hvx
          · exact absurd hvparam' hvparam
        exact h.defsOperandOK v hv_old
  · intro v hv
    by_cases hvx : v = x
    · subst hvx
      exact hdefsShape_x hv
    · by_cases hvparam : ∃ param arg,
          p.ops[x]? = some (.litCall param arg) ∧ v = param
      · obtain ⟨param, arg, hlit, rfl⟩ := hvparam
        obtain ⟨args, hparam, -⟩ := Prog.wf_lit hwf hlit
        constructor
        · intro b k hcon
          rw [hparam] at hcon
          cases hcon
        · intro b ix hcon
          rw [hparam] at hcon
          cases hcon
      · have hv_old : s.defs v := by
          rcases hdefs_new v hv with hv_old | hvx' | hvparam'
          · exact hv_old
          · exact absurd hvx' hvx
          · exact absurd hvparam' hvparam
        exact h.defsShape v hv_old
  · intro v hv
    rw [hblk']
    by_cases hvx : v = x
    · subst hvx
      exact Or.inr (Or.inl ⟨s.blk, regionSame_refl hshape
        h.pointValid.1, Or.inl (List.mem_of_getElem? hx)⟩)
    · by_cases hvparam : ∃ param arg,
          p.ops[x]? = some (.litCall param arg) ∧ v = param
      · obtain ⟨param, arg, hlit, hvparam⟩ := hvparam
        subst hvparam
        obtain ⟨args, hparam, -⟩ := Prog.wf_lit hwf hlit
        refine Or.inr (Or.inr ⟨args, hparam, ?_⟩)
        cases hclo : p.cloOf s.blk with
        | false => rfl
        | true =>
          have hnot := (hshape.2.2.2.2.2.2.1 s.blk x hclo
            (List.mem_of_getElem? hx)).1 v arg
          exact absurd hlit hnot
      · have hv_old : s.defs v := by
          rcases hdefs_new v hv with hv_old | hvx' | hvparam'
          · exact hv_old
          · exact absurd hvx' hvx
          · exact absurd hvparam' hvparam
        exact h.defsOrigin v hv_old
  · exact hdeferShape
  · intro f hf
    have hf' : f ∈ s.frames := hframes' ▸ hf
    rw [hiv']
    exact h.frameVals f hf'
  · intro f hf
    exact h.frameOriginValid f (hframes' ▸ hf)
  · intro f rest hframes
    rw [hblk']
    exact h.topBody f rest (hframes' ▸ hframes)
  · intro f g rest hframes
    exact h.stackBody f g rest (hframes' ▸ hframes)
  · exact hexecBefore
  · intro hframes
    rw [hblk']
    exact h.funcRegion (hframes' ▸ hframes)
  · intro f hframes
    exact h.frameRegion f (hframes' ▸ hframes)
  · intro w T hholder a₁ hkind
    constructor
    · intro v _ _ _ o _
      rw [hblk', hidx']
      exact hprovAll o
    · intro c inst path _ _ _ _ o _
      rw [hblk', hidx']
      exact hprovAll o

  · intro _ v hdefs hok except hsil o bobj henv htok hval
    rw [hblk', hidx'] at hsil htok
    have hval' := hval
    rw [hiv'] at hval'
    have hholder' : Holder p h.R s'
        (abstractStates p (s.blk, s.idx + 1)) (s'.env v)
        ((abstractStates p (s.blk, s.idx + 1)).vals v) :=
      Holder.env hdefs hok
    obtain ⟨hor, -, -, -⟩ := horigin _ _ hholder'
    rcases hor with ⟨T, hholder, hsub, htokexists⟩ | hdirect
    · rcases h.holderFine_of_le hle
          (fun w T hholder except hsil o htok =>
            h.provTokens w T hholder _
              (Or.inr (Or.inl ⟨except, hsil⟩)) o htok) hholder hsub htokexists
          hsil henv htok hval' with hfine | hexc
      · exact Or.inl ((hheap o).2 hfine)
      · exact Or.inr hexc
    · exact hdirect.1 except hsil o bobj henv htok hval
  · intro _ v hdefs hok except hsil hnotsil o henv hval hstrong
    rw [hblk', hidx'] at hsil
    have hval' := hval
    rw [hiv'] at hval'
    have hholder' : Holder p h.R s'
        (abstractStates p (s.blk, s.idx + 1)) (s'.env v)
        ((abstractStates p (s.blk, s.idx + 1)).vals v) :=
      Holder.env hdefs hok
    obtain ⟨hor, -, -, -⟩ := horigin _ _ hholder'
    rcases hor with ⟨T, hholder, hsub, htokexists⟩ | hdirect
    · rcases h.exceptionLatest_of_le hle
          (fun w T hholder except hsil o htok =>
            h.provTokens w T hholder _
              (Or.inr (Or.inl ⟨except, hsil⟩)) o htok) hholder hsub
          htokexists hsil hnotsil henv hval' hstrong with
        hfine | hexc | hunk | hprov_unknown
      · exact Or.inl ((hheap o).2 hfine)
      · exact (hexceptionGhost _ _ except o hholder' hsil hnotsil
          henv hval hstrong hexc).elim
          Or.inl (fun hsite => Or.inr (Or.inl hsite))
      · exact Or.inr (Or.inr (Or.inl hunk))
      · exact Or.inr (Or.inr (Or.inr hprov_unknown))
    · exact hdirect.2 except hsil hnotsil o henv hval hstrong

  · intro _
    rw [hblk', hidx']
    exact ⟨fun v hv => ⟨halphaVals' v hv, halphaDefs' v hv⟩,
      hprovAll⟩


/-- The address reading of a sequential step whose cells only grow,
from the old holder of an address value. -/
theorem Inv.alphaAddress_of_cells_mono {p : Prog} {s s' : CState}
    (h : Inv p s)
    (hiv' : s'.iv = s.iv) (hcells' : s'.cells = s.cells)
    (hcells_mono : ∀ c t, h.a.cells c t →
      (abstractStates p (s.blk, s.idx + 1)).cells c t)
    (horigin_addr : ∀ w T, Holder p h.R s'
        (abstractStates p (s.blk, s.idx + 1)) w T →
        ∀ inst path, w = .addr inst path →
        ∃ T₀, Holder p h.R s h.a w T₀ ∧ ∀ t, T₀ t → T t) :
    ∀ w T, Holder p h.R s'
        (abstractStates p (s.blk, s.idx + 1)) w T → AddressOnly T →
        ∀ inst path, w = .addr inst path →
        ∃ o path', T (.addr ⟨o, path'⟩) ∧
          ValToken p h.R s'.iv w (.addr ⟨o, path'⟩) ∧
          (∀ v, s'.cells (inst, path) = some v →
            ∃ t, ValToken p h.R s'.iv v t ∧
              (abstractStates p (s.blk, s.idx + 1)).cells
                ⟨o, path'⟩ t) ∧
          (s'.cells (inst, path) = none →
            (abstractStates p (s.blk, s.idx + 1)).cells
                ⟨o, path'⟩ .nil ∨
              (abstractStates p (s.blk, s.idx + 1)).cells
                ⟨o, path'⟩ .unknown) := by
  intro w T hholder haddr inst path hw
  obtain ⟨T₀, hholder₀, hsub⟩ := horigin_addr w T hholder inst path hw
  have haddr₀ : AddressOnly T₀ := fun t ht => haddr t (hsub t ht)
  obtain ⟨o, path', htok₀, hval, hcell, hnone⟩ :=
    h.alpha.2.2.2.1 w T₀ hholder₀ haddr₀ inst path hw
  refine ⟨o, path', hsub _ htok₀, by rw [hiv']; exact hval, ?_, ?_⟩
  · intro v hv
    rw [hcells'] at hv
    obtain ⟨t, ht, ha⟩ := hcell v hv
    exact ⟨t, by rw [hiv']; exact ht, hcells_mono _ t ha⟩
  · intro hv
    rw [hcells'] at hv
    rcases hnone hv with ha | ha
    · exact Or.inl (hcells_mono _ _ ha)
    · exact Or.inr (hcells_mono _ _ ha)

/-- The root reading of a sequential step whose cells only grow,
where a root the step defines reads its cells directly. -/
theorem Inv.alphaRoot_of_cells_mono {p : Prog} {s s' : CState}
    (h : Inv p s)
    (hiv' : s'.iv = s.iv) (hcells' : s'.cells = s.cells)
    (hcells_mono : ∀ c t, h.a.cells c t →
      (abstractStates p (s.blk, s.idx + 1)).cells c t)
    (hroot_old : ∀ r known inst, p.ops[r]? = some (.root known) →
      s'.defs r → s'.env r = .addr inst [] →
      (s.defs r ∧ s.env r = .addr inst []) ∨
      (∀ path path', PathCorr s'.iv path path' →
        (∀ v, s'.cells (inst, path) = some v →
          ∃ t, ValToken p h.R s'.iv v t ∧
            (abstractStates p (s.blk, s.idx + 1)).cells
              ⟨rootObj r known, path'⟩ t) ∧
        (s'.cells (inst, path) = none →
          (abstractStates p (s.blk, s.idx + 1)).cells
              ⟨rootObj r known, path'⟩ .nil ∨
            (abstractStates p (s.blk, s.idx + 1)).cells
              ⟨rootObj r known, path'⟩ .unknown))) :
    ∀ r known inst, p.ops[r]? = some (.root known) →
      s'.defs r → s'.env r = .addr inst [] →
      h.R inst (rootObj r known) →
      ∀ path path', PathCorr s'.iv path path' →
      (∀ v, s'.cells (inst, path) = some v →
        ∃ t, ValToken p h.R s'.iv v t ∧
          (abstractStates p (s.blk, s.idx + 1)).cells
            ⟨rootObj r known, path'⟩ t) ∧
      (s'.cells (inst, path) = none →
        (abstractStates p (s.blk, s.idx + 1)).cells
            ⟨rootObj r known, path'⟩ .nil ∨
          (abstractStates p (s.blk, s.idx + 1)).cells
            ⟨rootObj r known, path'⟩ .unknown) := by
  intro r known inst hr hdefs henv hR path path' hpath
  rcases hroot_old r known inst hr hdefs henv with
    ⟨hdefs_old, henv_old⟩ | hdirect
  · rw [hiv'] at hpath
    obtain ⟨hcell, hnone⟩ := h.alpha.2.2.2.2.1 r known inst hr
      hdefs_old henv_old hR path path' hpath
    constructor
    · intro v hv
      rw [hcells'] at hv
      obtain ⟨t, ht, ha⟩ := hcell v hv
      exact ⟨t, by rw [hiv']; exact ht, hcells_mono _ t ha⟩
    · intro hv
      rw [hcells'] at hv
      rcases hnone hv with ha | ha
      · exact Or.inl (hcells_mono _ _ ha)
      · exact Or.inr (hcells_mono _ _ ha)
  · exact hdirect path path' hpath

/-- The cell reading of a sequential step whose cells only gain
tokens. -/
theorem Inv.alphaCellsToken_of_cells_mono {p : Prog} {s s' : CState}
    (h : Inv p s)
    (hiv' : s'.iv = s.iv) (hcells' : s'.cells = s.cells)
    (hcells_mono : ∀ c t, h.a.cells c t →
      (abstractStates p (s.blk, s.idx + 1)).cells c t) :
    ∀ inst path o path', h.R inst o → PathCorr s'.iv path path' →
      (∀ w, s'.cells (inst, path) = some w →
        ∃ t, ValToken p h.R s'.iv w t ∧
          (abstractStates p (s.blk, s.idx + 1)).cells ⟨o, path'⟩ t) ∧
      (s'.cells (inst, path) = none →
        (abstractStates p (s.blk, s.idx + 1)).cells ⟨o, path'⟩ .nil ∨
        (abstractStates p (s.blk, s.idx + 1)).cells ⟨o, path'⟩
          .unknown) := by
  intro inst path o path' hR hpath
  rw [hiv'] at hpath
  obtain ⟨hsome, hnone⟩ := h.alphaCellsToken inst path o path'
    hR hpath
  refine ⟨fun w hw => ?_, fun hw => ?_⟩
  · rw [hcells'] at hw
    obtain ⟨t, ht, ha⟩ := hsome w hw
    exact ⟨t, by rw [hiv']; exact ht, hcells_mono _ t ha⟩
  · rw [hcells'] at hw
    rcases hnone hw with ha | ha
    · exact Or.inl (hcells_mono _ _ ha)
    · exact Or.inr (hcells_mono _ _ ha)


/-- The cell reading of a sequential step whose cells only grow,
where an address holder of the new state comes from an address
holder of the old, or reads its cells directly. -/
theorem Inv.alphaCells_of_cells_mono {p : Prog} {s s' : CState}
    (h : Inv p s)
    (hiv' : s'.iv = s.iv) (hcells' : s'.cells = s.cells)
    (hcells_mono : ∀ c t, h.a.cells c t →
      (abstractStates p (s.blk, s.idx + 1)).cells c t)
    (horigin_addr : ∀ w T, Holder2 p h.R s'
        (abstractStates p (s.blk, s.idx + 1)) w T →
        ∀ inst path₀, w = .addr inst path₀ →
        (∃ T₀, Holder2 p h.R s h.a w T₀ ∧ ∀ t, T₀ t → T t) ∨
        (∀ inst' path o path', h.R inst' o →
          PathCorr s'.iv path path' → inst' = inst →
          (∃ o' path'', T (.addr ⟨o', path''⟩) ∧ h.R inst' o' ∧
            (∀ v, s'.cells (inst', path) = some v →
              ∃ t, ValToken p h.R s'.iv v t ∧
                (abstractStates p (s.blk, s.idx + 1)).cells
                  ⟨o, path'⟩ t) ∧
            (s'.cells (inst', path) = none →
              (abstractStates p (s.blk, s.idx + 1)).cells
                  ⟨o, path'⟩ .nil ∨
                (abstractStates p (s.blk, s.idx + 1)).cells
                  ⟨o, path'⟩ .unknown)) ∨
          (T .unknown ∧
            (∀ v, s'.cells (inst', path) = some v →
              ∃ t, ValToken p h.R s'.iv v t ∧
                ((abstractStates p (s.blk, s.idx + 1)).cells
                    ⟨o, path'⟩ t ∨ t = .unknown)) ∧
            (s'.cells (inst', path) = none →
              (abstractStates p (s.blk, s.idx + 1)).cells
                  ⟨o, path'⟩ .nil ∨
                (abstractStates p (s.blk, s.idx + 1)).cells
                  ⟨o, path'⟩ .unknown ∨ True)))) :
    ∀ inst path o path', h.R inst o →
      PathCorr s'.iv path path' →
      ∀ w T path₀, Holder2 p h.R s'
          (abstractStates p (s.blk, s.idx + 1)) w T →
        w = .addr inst path₀ →
      (∃ o' path'', T (.addr ⟨o', path''⟩) ∧ h.R inst o' ∧
        (∀ v, s'.cells (inst, path) = some v →
          ∃ t, ValToken p h.R s'.iv v t ∧
            (abstractStates p (s.blk, s.idx + 1)).cells
              ⟨o, path'⟩ t) ∧
        (s'.cells (inst, path) = none →
          (abstractStates p (s.blk, s.idx + 1)).cells
              ⟨o, path'⟩ .nil ∨
            (abstractStates p (s.blk, s.idx + 1)).cells
              ⟨o, path'⟩ .unknown)) ∨
      (T .unknown ∧
        (∀ v, s'.cells (inst, path) = some v →
          ∃ t, ValToken p h.R s'.iv v t ∧
            ((abstractStates p (s.blk, s.idx + 1)).cells
                ⟨o, path'⟩ t ∨ t = .unknown)) ∧
        (s'.cells (inst, path) = none →
          (abstractStates p (s.blk, s.idx + 1)).cells
              ⟨o, path'⟩ .nil ∨
            (abstractStates p (s.blk, s.idx + 1)).cells
              ⟨o, path'⟩ .unknown ∨ True)) := by
  intro inst path o path' hR hpath w T path₀ hholder hw
  rcases horigin_addr w T hholder inst path₀ hw with
    ⟨T₀, hholder₀, hsub⟩ | hdirect
  · rw [hiv'] at hpath
    rcases h.alpha.2.2.2.2.2 inst path o path' hR hpath w T₀ path₀
        hholder₀ hw with
      ⟨o', path'', htok₀, hR', hcell, hnone⟩ |
      ⟨hunk₀, hcell, hnone⟩
    · refine Or.inl ⟨o', path'', hsub _ htok₀, hR', ?_, ?_⟩
      · intro v hv
        rw [hcells'] at hv
        obtain ⟨t, ht, ha⟩ := hcell v hv
        exact ⟨t, by rw [hiv']; exact ht, hcells_mono _ t ha⟩
      · intro hv
        rw [hcells'] at hv
        rcases hnone hv with ha | ha
        · exact Or.inl (hcells_mono _ _ ha)
        · exact Or.inr (hcells_mono _ _ ha)
    · refine Or.inr ⟨hsub _ hunk₀, ?_, ?_⟩
      · intro v hv
        rw [hcells'] at hv
        obtain ⟨t, ht, ha⟩ := hcell v hv
        refine ⟨t, by rw [hiv']; exact ht, ?_⟩
        rcases ha with ha | rfl
        · exact Or.inl (hcells_mono _ t ha)
        · exact Or.inr rfl
      · intro hv
        rw [hcells'] at hv
        rcases hnone hv with ha | ha | ha
        · exact Or.inl (hcells_mono _ _ ha)
        · exact Or.inr (Or.inl (hcells_mono _ _ ha))
        · exact Or.inr (Or.inr ha)
  · exact hdirect inst path o path' hR hpath rfl

/-- Provenance of the next point from the transfer, where a call
receiver holds a token there. -/
theorem prov_le_next_of_transfer {p : Prog} {s : CState} {x : Nat}
    (hx : (instrsOf p s.blk)[s.idx]? = some x)
    (htok : ∀ ei r fresh, p.ops[x]? = some (.call ei (some r) fresh) →
      ∃ t, (abstractStates p (s.blk, s.idx)).vals r t)
    {a : AState} (ha : a = abstractStates p (s.blk, s.idx))
    (hprov : ∀ o q, a.prov o q →
      (transfer p (abstractStates p (s.blk, s.idx)) x).prov o q) :
    ∀ o q, a.prov o q →
      (abstractStates p (s.blk, s.idx + 1)).prov o q :=
  fun o q hq => (sequential_le_abstractStates hx htok).2.2.1 o q
    (hprov o q hq)

theorem provAll_next_of_transfer {p : Prog} {s : CState} {x : Nat}
    (hx : (instrsOf p s.blk)[s.idx]? = some x)
    (htok : ∀ ei r fresh, p.ops[x]? = some (.call ei (some r) fresh) →
      ∃ t, (abstractStates p (s.blk, s.idx)).vals r t)
    {a : AState} (ha : a = abstractStates p (s.blk, s.idx))
    (hprovAll : ∀ o, ∃ q, a.prov o q) :
    ∀ o, ∃ q, (abstractStates p (s.blk, s.idx + 1)).prov o q := by
  intro o
  obtain ⟨q, hq⟩ := transfer_prov_nonempty (s :=
    abstractStates p (s.blk, s.idx)) (x := x) (o := o)
    (by rw [← ha]; exact hprovAll o)
  exact ⟨q, (sequential_le_abstractStates hx htok).2.2.1 o q hq⟩

theorem cells_le_next_of_transfer {p : Prog} {s : CState} {x : Nat}
    (hx : (instrsOf p s.blk)[s.idx]? = some x)
    {a : AState} (ha : a = abstractStates p (s.blk, s.idx))
    (hcells : ∀ c t, a.cells c t →
      (transfer p (abstractStates p (s.blk, s.idx)) x).cells c t) :
    ∀ c t, a.cells c t →
      (abstractStates p (s.blk, s.idx + 1)).cells c t :=
  fun c t ht => sequential_cells_le_abstractStates hx (hcells c t ht)


/-- The ghost after executing the point `pt`, with no allocation. -/
def Ghost.seqExec (g : Ghost) (pt : Point) : Ghost :=
  { g with exec := fun pt' => g.exec pt' ∨ pt' = pt }

theorem Inv.execBefore_seqExec {p : Prog} {s s' : CState}
    (h : Inv p s) (hblk' : s'.blk = s.blk)
    (hidx' : s'.idx = s.idx + 1) (hframes' : s'.frames = s.frames) :
    ∀ pt, (h.ghost.seqExec (s.blk, s.idx)).exec pt →
      Before p pt s' := by
  intro pt hpt
  rcases hpt with hpt | rfl
  · exact Before.seq hblk' hidx' hframes' (h.execBefore pt hpt)
  · exact Before.current_seq hblk' hidx'

theorem Inv.allocExec_seqExec {p : Prog} {s : CState}
    (h : Inv p s) :
    ∀ x inst, h.R inst (.site x) →
      ∃ pt, (h.ghost.seqExec (s.blk, s.idx)).exec pt ∧
        (instrsOf p pt.1)[pt.2]? = some x := by
  intro x inst hR
  obtain ⟨pt, hpt, hx⟩ := h.allocExec x inst hR
  exact ⟨pt, Or.inl hpt, hx⟩

theorem Inv.exceptionGhost_seqExec {p : Prog} {s s' : CState}
    (h : Inv p s) (hheap : s'.heap = s.heap) :
    ∀ w T' except o,
      Holder p h.R s' (abstractStates p (s.blk, s.idx + 1)) w T' →
      SilentExcept (abstractStates p (s.blk, s.idx + 1)) T' except →
      ¬ TokenSilent (abstractStates p (s.blk, s.idx + 1))
        (.obj except) →
      w = .obj o →
      ValToken p h.R s'.iv w (.obj except) → StrongAObj p except →
      (∃ x, except = .site x ∧ h.ghost.latest x = some o ∧
        ∀ e, (∃ b ∈ bodyBlocks p e, x ∈ instrsOf p b) →
          h.ghost.instEpoch o = h.ghost.allocEpoch x ∧
          h.ghost.allocEpoch x ≤ h.ghost.epoch e ∧
          HolderPlace p h.R s w) →
      LoggedFineObj s' o ∨
      (∃ x, except = .site x ∧
        (h.ghost.seqExec (s.blk, s.idx)).latest x = some o ∧
        ∀ e, (∃ b ∈ bodyBlocks p e, x ∈ instrsOf p b) →
          (h.ghost.seqExec (s.blk, s.idx)).instEpoch o =
            (h.ghost.seqExec (s.blk, s.idx)).allocEpoch x ∧
          (h.ghost.seqExec (s.blk, s.idx)).allocEpoch x ≤
            (h.ghost.seqExec (s.blk, s.idx)).epoch e ∧
          HolderPlace p h.R s' w) := by
  intro w T' except o hholder _ _ _ _ _ hexc
  obtain ⟨x, rfl, hlatest, hepoch⟩ := hexc
  refine Or.inr ⟨x, rfl, hlatest, fun e he => ?_⟩
  obtain ⟨hinst, halloc, -⟩ := hepoch e he
  exact ⟨hinst, halloc, hholder.place⟩


theorem Inv.exceptionGhost2_seqExec {p : Prog} {s s' : CState}
    (h : Inv p s) (hheap : s'.heap = s.heap) :
    ∀ w T' except o,
      Holder2 p h.R s' (abstractStates p (s.blk, s.idx + 1)) w T' →
      SilentExcept (abstractStates p (s.blk, s.idx + 1)) T' except →
      ¬ TokenSilent (abstractStates p (s.blk, s.idx + 1))
        (.obj except) →
      w = .obj o →
      ValToken p h.R s'.iv w (.obj except) → StrongAObj p except →
      (∃ x, except = .site x ∧ h.ghost.latest x = some o ∧
        ∀ e, (∃ b ∈ bodyBlocks p e, x ∈ instrsOf p b) →
          h.ghost.instEpoch o = h.ghost.allocEpoch x ∧
          h.ghost.allocEpoch x ≤ h.ghost.epoch e ∧
          HolderPlace p h.R s w) →
      LoggedFineObj s' o ∨
      (∃ x, except = .site x ∧
        (h.ghost.seqExec (s.blk, s.idx)).latest x = some o ∧
        ∀ e, (∃ b ∈ bodyBlocks p e, x ∈ instrsOf p b) →
          (h.ghost.seqExec (s.blk, s.idx)).instEpoch o =
            (h.ghost.seqExec (s.blk, s.idx)).allocEpoch x ∧
          (h.ghost.seqExec (s.blk, s.idx)).allocEpoch x ≤
            (h.ghost.seqExec (s.blk, s.idx)).epoch e ∧
          HolderPlace p h.R s' w) := by
  intro w T' except o hholder _ _ _ _ _ hexc
  obtain ⟨x, rfl, hlatest, hepoch⟩ := hexc
  refine Or.inr ⟨x, rfl, hlatest, fun e he => ?_⟩
  obtain ⟨hinst, halloc, -⟩ := hepoch e he
  exact ⟨hinst, halloc, hholder.place⟩


theorem Inv.step_skip {p : Prog} (hwf : p.wf = true)
    (hshape : Shape p) {s : CState} (h : Inv p s)
    {x : Nat} {op : Op}
    (hx : (instrsOf p s.blk)[s.idx]? = some x)
    (hop : p.ops[x]? = some op)
    (hop' : match op with
      | .phi _ | .litParam _ | .root false | .fieldAddr _ _
      | .indexAddr _ _ => True
      | _ => False) :
    ∃ h' : Inv p { s with idx := s.idx + 1 },
      h'.R = h.R ∧ h'.ghost = h.ghost.seqExec (s.blk, s.idx) ∧
      h'.a = abstractStates p (s.blk, s.idx + 1) := by
  have ha_eq : h.a = abstractStates p (s.blk, s.idx) := by
    rcases h.alphaPoint with heq | ⟨hnone, -, -, -, -⟩
    · exact heq
    · rw [hx] at hnone
      cases hnone
  have htransfer : transfer p (abstractStates p (s.blk, s.idx)) x =
      { abstractStates p (s.blk, s.idx) with
        defs := fun y =>
          (abstractStates p (s.blk, s.idx)).defs y ∨ y = x } := by
    unfold transfer
    rw [hop]
    cases op with
    | root known => cases known <;> simp_all
    | _ => simp_all
  refine h.transport_sequential hwf hshape hx rfl rfl rfl rfl ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_

  · exact h.deferShape
  · intro d hd
    exact Or.inl hd
  · intro v hv
    exact hv
  · intro v hv
    exact Or.inl hv
  · intro v _ _
    rfl
  · refine prov_le_next_of_transfer hx ?_ ha_eq ?_
    · intro ei r fresh hcall
      rw [hop] at hcall
      cases hcall
      cases hop'
    · intro o q hq
      rw [htransfer, ← ha_eq]
      exact hq
  · intro o
    constructor <;> intro hfine <;> exact hfine
  · refine provAll_next_of_transfer hx ?_ ha_eq h.provAll
    intro ei r fresh hcall
    rw [hop] at hcall
    cases hcall
    cases hop'
  · exact h.snapShape
  · intro hdefs
    exact h.defsShape x hdefs
  · exact h.rootRel
  · intro v hvnew hv
    rcases hvnew with rfl | ⟨param, arg, hlit, rfl⟩
    · obtain ⟨t, ht, ha⟩ := h.alpha.1 v hv
      refine ⟨t, ht, sequential_vals_le_abstractStates hx ?_⟩
      rw [htransfer]
      rw [← ha_eq]
      exact ha
    · rw [hop] at hlit
      cases hlit
      cases hop'
  · intro v hvnew
    apply sequential_defs_le_abstractStates hx
    rw [htransfer]
    rcases hvnew with rfl | ⟨param, arg, hlit, rfl⟩
    · exact Or.inr rfl
    · rw [hop] at hlit
      cases hlit
      cases hop'
  · intro w T hholder hcase
    rcases hcase with ⟨v, hvnew, hdefs, hw, hT⟩ |
      ⟨m, e, env, defs, v, known, rfl, hdefs, hm, henv, hdefs',
        hr, hw, hT⟩ |
      ⟨cc, inst, path, hT, hR, hpath, hcell, hload⟩
    · rcases hvnew with rfl | ⟨param, arg, hlit, rfl⟩
      · refine Or.inl ⟨h.a.vals v, ?_, ?_, ?_⟩
        · rw [hw]
          exact Holder.env hdefs
            (operandOK_of_mem_instr hshape h.pointValid.1
              (List.mem_of_getElem? hx))
        · intro t ht
          rw [hT]
          apply sequential_vals_le_abstractStates hx
          rw [htransfer, ← ha_eq]
          exact ht
        · obtain ⟨tok, ht, ha⟩ := h.alpha.1 v hdefs
          exact ⟨tok, ha, by rw [hw]; exact ht⟩
      · rw [hop] at hlit
        cases hlit
        cases hop'
    · rw [hop] at hm
      cases hm
      cases hop'
    · refine Or.inl ⟨h.a.cells cc,
        Holder.cell hR hpath hcell hload, ?_, ?_⟩
      · intro t ht
        rw [hT]
        apply sequential_cells_le_abstractStates hx
        rw [htransfer, ← ha_eq]
        exact ht
      · exact h.holder_token_exists
          (Holder.cell hR hpath hcell hload)
  · intro w T hholder hcase
    rcases hcase with ⟨v, hvnew, hdefs, hw, hT⟩ |
      ⟨m, e, env, defs, v, known, rfl, hdefs, hm, henv, hdefs',
        hr, hw, hT⟩ |
      ⟨cc, inst, path, hT, hR, hpath, hcell⟩
    · rcases hvnew with rfl | ⟨param, arg, hlit, rfl⟩
      · refine Or.inl ⟨h.a.vals v, ?_, ?_, ?_⟩
        · rw [hw]
          exact Holder2.env hdefs
            (operandOK_of_mem_instr hshape h.pointValid.1
              (List.mem_of_getElem? hx))
        · intro t ht
          rw [hT]
          apply sequential_vals_le_abstractStates hx
          rw [htransfer, ← ha_eq]
          exact ht
        · obtain ⟨tok, ht, ha⟩ := h.alpha.1 v hdefs
          exact ⟨tok, ha, by rw [hw]; exact ht⟩
      · rw [hop] at hlit
        cases hlit
        cases hop'
    · rw [hop] at hm
      cases hm
      cases hop'
    · refine Or.inl ⟨h.a.cells cc,
        Holder2.cell hR hpath hcell, ?_, ?_⟩
      · intro t ht
        rw [hT]
        apply sequential_cells_le_abstractStates hx
        rw [htransfer, ← ha_eq]
        exact ht
      · exact h.holder2_token_exists
          (Holder2.cell hR hpath hcell)
  · refine h.alphaAddress_of_cells_mono (s' := { s with idx := s.idx + 1 }) rfl rfl ?_ ?_
    · refine cells_le_next_of_transfer hx ha_eq ?_
      intro c t ht
      rw [htransfer, ← ha_eq]
      exact ht
    · intro w T hholder inst path hw
      cases hholder with
      | env hdefs hok =>
        rename_i v
        exact ⟨h.a.vals v, Holder.env hdefs hok, fun t ht =>
          sequential_vals_le_abstractStates hx (by
            rw [htransfer, ← ha_eq]
            exact ht)⟩
      | cell hR hpath hcell hload =>
        rename_i cc inst₀ path₀
        exact ⟨h.a.cells cc, Holder.cell hR hpath hcell hload,
          fun t ht => sequential_cells_le_abstractStates hx (by
            rw [htransfer, ← ha_eq]
            exact ht)⟩
      | frame hf hdefs hok =>
        rename_i f v
        exact ⟨_, Holder.frame hf hdefs hok, fun t ht => ht⟩
      | defer hd hdefs hr =>
        rename_i d v known
        exact ⟨_, Holder.defer hd hdefs hr, fun t ht => ht⟩
      | snap hdefs hm henv hdefs' hr =>
        rename_i m e v env defs known
        exact ⟨_, Holder.snap hdefs hm henv hdefs' hr,
          fun t ht => ht⟩
  · refine h.alphaRoot_of_cells_mono (s' := { s with idx := s.idx + 1 }) rfl rfl ?_ ?_
    · refine cells_le_next_of_transfer hx ha_eq ?_
      intro c t ht
      rw [htransfer, ← ha_eq]
      exact ht
    · intro r known inst hr hdefs henv
      exact Or.inl ⟨hdefs, henv⟩
  · refine h.alphaCells_of_cells_mono
      (s' := { s with idx := s.idx + 1 }) rfl rfl ?_ ?_
    · refine cells_le_next_of_transfer hx ha_eq ?_
      intro c t ht
      rw [htransfer, ← ha_eq]
      exact ht
    · intro w T hholder inst path₀ hw
      refine Or.inl ?_
      cases hholder with
      | env hdefs hok =>
        rename_i v
        exact ⟨h.a.vals v, Holder2.env hdefs hok, fun t ht =>
          sequential_vals_le_abstractStates hx (by
            rw [htransfer, ← ha_eq]
            exact ht)⟩
      | cell hR hpath hcell =>
        rename_i cc inst₁ path₁
        exact ⟨h.a.cells cc, Holder2.cell hR hpath hcell,
          fun t ht => sequential_cells_le_abstractStates hx (by
            rw [htransfer, ← ha_eq]
            exact ht)⟩
      | frame hf hdefs hok =>
        rename_i f v
        exact ⟨_, Holder2.frame hf hdefs hok, fun t ht => ht⟩
      | defer hd hdefs hr =>
        rename_i d v known
        exact ⟨_, Holder2.defer hd hdefs hr, fun t ht => ht⟩
      | snap hdefs hm henv hdefs' hr =>
        rename_i m e v env defs known
        exact ⟨_, Holder2.snap hdefs hm henv hdefs' hr,
          fun t ht => ht⟩
  · refine h.alphaCellsToken_of_cells_mono rfl rfl ?_
    refine cells_le_next_of_transfer hx ha_eq ?_
    intro c t ht
    rw [htransfer, ← ha_eq]
    exact ht
  · exact h.execBefore_seqExec rfl rfl rfl
  · exact h.allocExec_seqExec
  · intro x inst hlatest
    exact h.latestRel x inst hlatest
  · intro r y hchain hstrong hdefs o henv
    obtain ⟨ei, recv, fresh, hcall⟩ := chainOrigin_call hchain
    have hrx : r ≠ x := by
      intro hcon
      subst hcon
      rw [hop] at hcall
      cases hcall
      cases hop'
    exact h.chainLatest r y hchain hstrong hdefs o henv
  · exact h.exceptionGhost_seqExec rfl
  · exact h.exceptionGhost2_seqExec rfl

theorem Inv.step_nilConst {p : Prog} (hwf : p.wf = true)
    (hshape : Shape p) {s : CState} (h : Inv p s) {x : Nat}
    (hx : (instrsOf p s.blk)[s.idx]? = some x)
    (hop : p.ops[x]? = some .nilConst) :
    ∃ h' : Inv p { s with
        idx := s.idx + 1,
        env := fun y => if y = x then .nil else s.env y,
        defs := fun y => s.defs y ∨ y = x },
      h'.R = h.R ∧ h'.ghost = h.ghost.seqExec (s.blk, s.idx) ∧
      h'.a = abstractStates p (s.blk, s.idx + 1) := by
  have ha_eq : h.a = abstractStates p (s.blk, s.idx) := by
    rcases h.alphaPoint with heq | ⟨hnone, -, -, -, -⟩
    · exact heq
    · rw [hx] at hnone
      cases hnone
  have htransfer : transfer p (abstractStates p (s.blk, s.idx)) x =
      (abstractStates p (s.blk, s.idx)).setVal x
        (fun t => t = .nil) := by
    unfold transfer
    rw [hop]
  refine h.transport_sequential hwf hshape hx rfl rfl rfl rfl ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_

  · exact h.deferShape
  · intro d hd
    exact Or.inl hd
  · intro v hv
    exact Or.inl hv
  · intro v hv
    rcases hv with hv | rfl
    · exact Or.inl hv
    · exact Or.inr (Or.inl rfl)
  · intro v hvx _
    simp only [hvx, if_false]
  · refine prov_le_next_of_transfer hx ?_ ha_eq ?_
    · intro ei r fresh hcall
      rw [hop] at hcall
      cases hcall
    · intro o q hq
      rw [htransfer]
      unfold AState.setVal
      rw [← ha_eq]
      exact hq
  · intro o
    constructor <;> intro hfine <;> exact hfine
  · refine provAll_next_of_transfer hx ?_ ha_eq h.provAll
    intro ei r fresh hcall
    rw [hop] at hcall
    cases hcall
  · intro m e hm hdefs
    have hmx : m ≠ x := by
      intro hcon
      subst hcon
      rw [hop] at hm
      cases hm
    rcases hdefs with hdefs | rfl
    · obtain ⟨env, defs, henv, hshape'⟩ := h.snapShape m e hm hdefs
      refine ⟨env, defs, ?_, fun v hv => ?_⟩
      · simp only [hmx, if_false]
        exact henv
      · obtain ⟨hcap, hdefsv, known, inst, hr, henvv, hR⟩ :=
          hshape' v hv
        exact ⟨hcap, Or.inl hdefsv, known, inst, hr, henvv, hR⟩
    · exact absurd rfl hmx
  · intro _
    constructor
    · intro b k hcon
      rw [hop] at hcon
      cases hcon
    · intro b ix hcon
      rw [hop] at hcon
      cases hcon
  · intro r known inst hr hdefs henv
    have hrx : r ≠ x := by
      intro hcon
      subst hcon
      rw [hop] at hr
      cases hr
    rcases hdefs with hdefs | rfl
    · apply h.rootRel r known inst hr hdefs
      simp only [hrx, if_false] at henv
      exact henv
    · exact absurd rfl hrx
  · intro v hvnew _
    rcases hvnew with rfl | ⟨param, arg, hlit, rfl⟩
    · refine ⟨.nil, by simp only [if_true]; trivial, sequential_vals_le_abstractStates hx ?_⟩
      rw [htransfer]
      unfold AState.setVal
      simp
    · rw [hop] at hlit
      cases hlit
  · intro v hvnew
    apply sequential_defs_le_abstractStates hx
    rw [htransfer]
    unfold AState.setVal
    rcases hvnew with rfl | ⟨param, arg, hlit, rfl⟩
    · exact Or.inr rfl
    · rw [hop] at hlit
      cases hlit
  · intro w T hholder hcase
    rcases hcase with ⟨v, hvnew, hdefs, hw, hT⟩ |
      ⟨m, e, env, defs, v, known, rfl, hdefs, hm, henv, hdefs',
        hr, hw, hT⟩ |
      ⟨cc, inst, path, hT, hR, hpath, hcell, hload⟩
    · rcases hvnew with rfl | ⟨param, arg, hlit, rfl⟩
      · refine Or.inr ⟨?_, ?_⟩
        · intro except hsil o bobj hw' htok hval
          rw [hw] at hw'
          simp only [if_true] at hw'
          cases hw'
        · intro except hsil hnotsil o hw' hval hstrong
          rw [hw] at hw'
          simp only [if_true] at hw'
          cases hw'
      · rw [hop] at hlit
        cases hlit
    · rw [hop] at hm
      cases hm
    · have hload_old : LoadableCell p h.R s inst cc := by
        obtain ⟨r, known, hr, hdefs, henv, hRr, hobj⟩ := hload
        have hrx : r ≠ x := by
          intro hcon
          subst hcon
          rw [hop] at hr
          cases hr
        rcases hdefs with hdefs | rfl
        · refine ⟨r, known, hr, hdefs, ?_, hRr, hobj⟩
          simp only [hrx, if_false] at henv
          exact henv
        · exact absurd rfl hrx
      refine Or.inl ⟨h.a.cells cc,
        Holder.cell hR hpath hcell hload_old, ?_, ?_⟩
      · intro t ht
        rw [hT]
        apply sequential_cells_le_abstractStates hx
        rw [htransfer]
        unfold AState.setVal
        rw [← ha_eq]
        exact ht
      · exact h.holder_token_exists
          (Holder.cell hR hpath hcell hload_old)
  · intro w T hholder hcase
    rcases hcase with ⟨v, hvnew, hdefs, hw, hT⟩ |
      ⟨m, e, env, defs, v, known, rfl, hdefs, hm, henv, hdefs',
        hr, hw, hT⟩ |
      ⟨cc, inst, path, hT, hR, hpath, hcell⟩
    · rcases hvnew with rfl | ⟨param, arg, hlit, rfl⟩
      · refine Or.inr ⟨?_, ?_⟩
        · intro except hsil o bobj hw' htok hval
          rw [hw] at hw'
          simp only [if_true] at hw'
          cases hw'
        · intro except hsil hnotsil o hw' hval hstrong
          rw [hw] at hw'
          simp only [if_true] at hw'
          cases hw'
      · rw [hop] at hlit
        cases hlit
    · rw [hop] at hm
      cases hm
    · refine Or.inl ⟨h.a.cells cc,
        Holder2.cell hR hpath hcell, ?_, ?_⟩
      · intro t ht
        rw [hT]
        apply sequential_cells_le_abstractStates hx
        rw [htransfer]
        unfold AState.setVal
        rw [← ha_eq]
        exact ht
      · exact h.holder2_token_exists
          (Holder2.cell hR hpath hcell)
  · refine h.alphaAddress_of_cells_mono
      (s' := _) rfl rfl ?_ ?_
    · refine cells_le_next_of_transfer hx ha_eq ?_
      intro c t ht
      rw [htransfer]
      unfold AState.setVal
      rw [← ha_eq]
      exact ht
    · intro w T hholder inst path hw
      cases hholder with
      | env hdefs hok =>
        rename_i v
        have hvx : v ≠ x := by
          intro hcon
          subst hcon
          simp only [if_true] at hw
          cases hw
        rcases hdefs with hdefs | rfl
        · refine ⟨h.a.vals v, ?_, fun t ht =>
            sequential_vals_le_abstractStates hx (by
              rw [htransfer]
              unfold AState.setVal
              simp only [hvx, if_false]
              rw [← ha_eq]
              exact ht)⟩
          show Holder p h.R s h.a
            ((fun y => if y = x then CVal.nil else s.env y) v)
            (h.a.vals v)
          simp only [hvx, if_false]
          exact Holder.env hdefs hok
        · exact absurd rfl hvx
      | cell hR hpath hcell hload =>
        rename_i cc inst₀ path₀
        have hload_old : LoadableCell p h.R s inst₀ cc := by
          obtain ⟨r, known, hr, hdefs, henv, hRr, hobj⟩ := hload
          have hrx : r ≠ x := by
            intro hcon
            subst hcon
            rw [hop] at hr
            cases hr
          rcases hdefs with hdefs | rfl
          · refine ⟨r, known, hr, hdefs, ?_, hRr, hobj⟩
            simp only [hrx, if_false] at henv
            exact henv
          · exact absurd rfl hrx
        exact ⟨h.a.cells cc, Holder.cell hR hpath hcell hload_old,
          fun t ht => sequential_cells_le_abstractStates hx (by
            rw [htransfer]
            unfold AState.setVal
            rw [← ha_eq]
            exact ht)⟩
      | frame hf hdefs hok =>
        rename_i f v
        exact ⟨_, Holder.frame hf hdefs hok, fun t ht => ht⟩
      | defer hd hdefs hr =>
        rename_i d v known
        exact ⟨_, Holder.defer hd hdefs hr, fun t ht => ht⟩
      | snap hdefs hm henv hdefs' hr =>
        rename_i m e v env defs known
        have hmx : m ≠ x := by
          intro hcon
          subst hcon
          rw [hop] at hm
          cases hm
        rcases hdefs with hdefs | rfl
        · have henv_old : s.env m = .closure e env defs := by
            simp only [hmx, if_false] at henv
            exact henv
          exact ⟨_, Holder.snap hdefs hm henv_old hdefs' hr,
            fun t ht => ht⟩
        · exact absurd rfl hmx
  · refine h.alphaRoot_of_cells_mono
      (s' := _) rfl rfl ?_ ?_
    · refine cells_le_next_of_transfer hx ha_eq ?_
      intro c t ht
      rw [htransfer]
      unfold AState.setVal
      rw [← ha_eq]
      exact ht
    · intro r known inst hr hdefs henv
      have hrx : r ≠ x := by
        intro hcon
        subst hcon
        rw [hop] at hr
        cases hr
      rcases hdefs with hdefs | rfl
      · refine Or.inl ⟨hdefs, ?_⟩
        simp only [hrx, if_false] at henv
        exact henv
      · exact absurd rfl hrx
  · refine h.alphaCells_of_cells_mono (s' := _) rfl rfl ?_ ?_
    · refine cells_le_next_of_transfer hx ha_eq ?_
      intro c t ht
      rw [htransfer]
      unfold AState.setVal
      rw [← ha_eq]
      exact ht
    · intro w T hholder inst path₀ hw
      refine Or.inl ?_
      cases hholder with
      | env hdefs hok =>
        rename_i v
        have hvx : v ≠ x := by
          intro hcon
          subst hcon
          simp only [if_true] at hw
          cases hw
        rcases hdefs with hdefs | rfl
        · refine ⟨h.a.vals v, ?_, fun t ht =>
            sequential_vals_le_abstractStates hx (by
              rw [htransfer]
              unfold AState.setVal
              simp only [hvx, if_false]
              rw [← ha_eq]
              exact ht)⟩
          show Holder2 p h.R s h.a
            ((fun y => if y = x then CVal.nil else s.env y) v)
            (h.a.vals v)
          simp only [hvx, if_false]
          exact Holder2.env hdefs hok
        · exact absurd rfl hvx
      | cell hR hpath hcell =>
        rename_i cc inst₁ path₁
        exact ⟨h.a.cells cc, Holder2.cell hR hpath hcell,
          fun t ht => sequential_cells_le_abstractStates hx (by
            rw [htransfer]
            unfold AState.setVal
            rw [← ha_eq]
            exact ht)⟩
      | frame hf hdefs hok =>
        rename_i f v
        exact ⟨_, Holder2.frame hf hdefs hok, fun t ht => ht⟩
      | defer hd hdefs hr =>
        rename_i d v known
        exact ⟨_, Holder2.defer hd hdefs hr, fun t ht => ht⟩
      | snap hdefs hm henv hdefs' hr =>
        rename_i m e v env defs known
        have hmx : m ≠ x := by
          intro hcon
          subst hcon
          rw [hop] at hm
          cases hm
        rcases hdefs with hdefs | rfl
        · have henv_old : s.env m = .closure e env defs := by
            simp only [hmx, if_false] at henv
            exact henv
          exact ⟨_, Holder2.snap hdefs hm henv_old hdefs' hr,
            fun t ht => ht⟩
        · exact absurd rfl hmx
  · refine h.alphaCellsToken_of_cells_mono rfl rfl ?_
    refine cells_le_next_of_transfer hx ha_eq ?_
    intro c t ht
    rw [htransfer, ← ha_eq]
    exact ht
  · exact h.execBefore_seqExec rfl rfl rfl
  · exact h.allocExec_seqExec
  · intro y inst hlatest
    exact h.latestRel y inst hlatest
  · intro r y hchain hstrong hdefs o henv
    obtain ⟨ei, recv, fresh, hcall⟩ := chainOrigin_call hchain
    have hrx : r ≠ x := by
      intro hcon
      subst hcon
      rw [hop] at hcall
      cases hcall
    rcases hdefs with hdefs | rfl
    · apply h.chainLatest r y hchain hstrong hdefs o
      simp only [hrx, if_false] at henv
      exact henv
    · exact absurd rfl hrx
  · exact h.exceptionGhost_seqExec rfl
  · exact h.exceptionGhost2_seqExec rfl

theorem Inv.step_litCall {p : Prog} (hwf : p.wf = true)
    (hshape : Shape p) {s : CState} (h : Inv p s)
    {x param arg : Nat}
    (hx : (instrsOf p s.blk)[s.idx]? = some x)
    (hop : p.ops[x]? = some (.litCall param arg))
    (harg : s.defs arg) :
    ∃ h' : Inv p { s with
        idx := s.idx + 1,
        env := fun y => if y = x ∨ y = param then s.env arg
          else s.env y,
        defs := fun y => s.defs y ∨ y = x ∨ y = param },
      h'.R = h.R ∧ h'.ghost = h.ghost.seqExec (s.blk, s.idx) ∧
      h'.a = abstractStates p (s.blk, s.idx + 1) := by
  have ha_eq : h.a = abstractStates p (s.blk, s.idx) := by
    rcases h.alphaPoint with heq | ⟨hnone, -, -, -, -⟩
    · exact heq
    · rw [hx] at hnone
      cases hnone
  obtain ⟨args, hparam, harg_mem⟩ := Prog.wf_lit hwf hop
  have hclo : p.cloOf s.blk = false := by
    cases hclo : p.cloOf s.blk with
    | false => rfl
    | true =>
      have hnot := (hshape.2.2.2.2.2.2.1 s.blk x hclo
        (List.mem_of_getElem? hx)).1 param arg
      exact absurd hop hnot
  have hok_arg : operandOK p s.blk arg := by
    have hok0 := hshape.2.2.2.2.2.1 param args hparam arg harg_mem
    apply operandOK_of_regionSame hshape _ hok0
    left
    constructor
    · obtain ⟨blk, hb, -⟩ := Prog.wf_entry hwf
      unfold Prog.cloOf
      rw [hb]
      simp [Prog.wf_entry_main hwf hb]
    · exact hclo
  have htransfer : transfer p (abstractStates p (s.blk, s.idx)) x =
      { (abstractStates p (s.blk, s.idx)).setVal x
          ((abstractStates p (s.blk, s.idx)).vals arg) with
        vals := fun y t => if y = param then
            (abstractStates p (s.blk, s.idx)).vals arg t
          else ((abstractStates p (s.blk, s.idx)).setVal x
            ((abstractStates p (s.blk, s.idx)).vals arg)).vals y t,
        ctx := fun y k => if y = param then
            (abstractStates p (s.blk, s.idx)).ctx arg k
          else (abstractStates p (s.blk, s.idx)).ctx y k,
        defs := fun y =>
          (abstractStates p (s.blk, s.idx)).defs y ∨ y = x ∨
            y = param } := by
    unfold transfer
    rw [hop]
  have hvals_new : ∀ v, v = x ∨ v = param → ∀ t,
      h.a.vals arg t →
      (abstractStates p (s.blk, s.idx + 1)).vals v t := by
    intro v hv t ht
    apply sequential_vals_le_abstractStates hx
    rw [htransfer, ← ha_eq]
    rcases hv with rfl | rfl
    · by_cases hxp : v = param
      · simp only [hxp, if_true]
        exact ht
      · simp only [hxp, if_false]
        unfold AState.setVal
        simp only [if_true]
        exact ht
    · simp only [if_true]
      exact ht
  refine h.transport_sequential hwf hshape hx rfl rfl rfl rfl ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_

  · exact h.deferShape
  · intro d hd
    exact Or.inl hd
  · intro v hv
    exact Or.inl hv
  · intro v hv
    rcases hv with hv | rfl | rfl
    · exact Or.inl hv
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨v, arg, hop, rfl⟩)
  · intro v hvx hvparam
    simp only [hvx, hvparam param arg hop, or_false, if_false]
  · refine prov_le_next_of_transfer hx ?_ ha_eq ?_
    · intro ei r fresh hcall
      rw [hop] at hcall
      cases hcall
    · intro o q hq
      rw [htransfer]
      rw [← ha_eq]
      exact hq
  · intro o
    constructor <;> intro hfine <;> exact hfine
  · refine provAll_next_of_transfer hx ?_ ha_eq h.provAll
    intro ei r fresh hcall
    rw [hop] at hcall
    cases hcall
  · intro m e hm hdefs
    have hmx : m ≠ x := by
      intro hcon
      subst hcon
      rw [hop] at hm
      cases hm
    have hmparam : m ≠ param := by
      intro hcon
      subst hcon
      rw [hparam] at hm
      cases hm
    rcases hdefs with hdefs | rfl | rfl
    · obtain ⟨env, defs, henv, hshape'⟩ := h.snapShape m e hm hdefs
      refine ⟨env, defs, ?_, fun v hv => ?_⟩
      · simp only [hmx, hmparam, or_false, if_false]
        exact henv
      · obtain ⟨hcap, hdefsv, known, inst, hr, henvv, hR⟩ :=
          hshape' v hv
        exact ⟨hcap, Or.inl hdefsv, known, inst, hr, henvv, hR⟩
    · exact absurd rfl hmx
    · exact absurd rfl hmparam
  · intro _
    constructor
    · intro b k hcon
      rw [hop] at hcon
      cases hcon
    · intro b ix hcon
      rw [hop] at hcon
      cases hcon
  · intro r known inst hr hdefs henv
    have hrx : r ≠ x := by
      intro hcon
      subst hcon
      rw [hop] at hr
      cases hr
    have hrparam : r ≠ param := by
      intro hcon
      subst hcon
      rw [hparam] at hr
      cases hr
    rcases hdefs with hdefs | rfl | rfl
    · apply h.rootRel r known inst hr hdefs
      simp only [hrx, hrparam, or_false, if_false] at henv
      exact henv
    · exact absurd rfl hrx
    · exact absurd rfl hrparam
  · intro v hvnew _
    obtain ⟨t, ht, ha⟩ := h.alpha.1 arg harg
    refine ⟨t, ?_, hvals_new v (by
      rcases hvnew with rfl | ⟨param', arg', hlit, rfl⟩
      · exact Or.inl rfl
      · rw [hop] at hlit
        cases hlit
        exact Or.inr rfl) t ha⟩
    rcases hvnew with rfl | ⟨param', arg', hlit, rfl⟩
    · simp only [true_or, if_true]
      exact ht
    · rw [hop] at hlit
      cases hlit
      simp only [or_true, if_true]
      exact ht
  · intro v hvnew
    apply sequential_defs_le_abstractStates hx
    rw [htransfer]
    rcases hvnew with rfl | ⟨param', arg', hlit, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · rw [hop] at hlit
      cases hlit
      exact Or.inr (Or.inr rfl)
  · intro w T hholder hcase
    rcases hcase with ⟨v, hvnew, hdefs, hw, hT⟩ |
      ⟨m, e, env, defs, v, known, rfl, hdefs, hm, henv, hdefs',
        hr, hw, hT⟩ |
      ⟨cc, inst, path, hT, hR, hpath, hcell, hload⟩
    · refine Or.inl ⟨h.a.vals arg, ?_, ?_, ?_⟩
      · rw [hw]
        rcases hvnew with rfl | ⟨param', arg', hlit, rfl⟩
        · simp only [true_or, if_true]
          exact Holder.env harg hok_arg
        · rw [hop] at hlit
          cases hlit
          simp only [or_true, if_true]
          exact Holder.env harg hok_arg
      · intro t ht
        rw [hT]
        apply hvals_new v _ t ht
        rcases hvnew with rfl | ⟨param', arg', hlit, rfl⟩
        · exact Or.inl rfl
        · rw [hop] at hlit
          cases hlit
          exact Or.inr rfl
      · obtain ⟨tok, ht, ha⟩ := h.alpha.1 arg harg
        refine ⟨tok, ha, ?_⟩
        rw [hw]
        rcases hvnew with rfl | ⟨param', arg', hlit, rfl⟩
        · simp only [true_or, if_true]
          exact ht
        · rw [hop] at hlit
          cases hlit
          simp only [or_true, if_true]
          exact ht
    · rw [hop] at hm
      cases hm
    · have hload_old : LoadableCell p h.R s inst cc := by
        obtain ⟨r, known, hr, hdefs, henv, hRr, hobj⟩ := hload
        have hrx : r ≠ x := by
          intro hcon
          subst hcon
          rw [hop] at hr
          cases hr
        have hrparam : r ≠ param := by
          intro hcon
          subst hcon
          rw [hparam] at hr
          cases hr
        rcases hdefs with hdefs | rfl | rfl
        · refine ⟨r, known, hr, hdefs, ?_, hRr, hobj⟩
          simp only [hrx, hrparam, or_false, if_false] at henv
          exact henv
        · exact absurd rfl hrx
        · exact absurd rfl hrparam
      refine Or.inl ⟨h.a.cells cc,
        Holder.cell hR hpath hcell hload_old, ?_, ?_⟩
      · intro t ht
        rw [hT]
        apply sequential_cells_le_abstractStates hx
        rw [htransfer, ← ha_eq]
        exact ht
      · exact h.holder_token_exists
          (Holder.cell hR hpath hcell hload_old)
  · intro w T hholder hcase
    rcases hcase with ⟨v, hvnew, hdefs, hw, hT⟩ |
      ⟨m, e, env, defs, v, known, rfl, hdefs, hm, henv, hdefs',
        hr, hw, hT⟩ |
      ⟨cc, inst, path, hT, hR, hpath, hcell⟩
    · refine Or.inl ⟨h.a.vals arg, ?_, ?_, ?_⟩
      · rw [hw]
        rcases hvnew with rfl | ⟨param', arg', hlit, rfl⟩
        · simp only [true_or, if_true]
          exact Holder2.env harg hok_arg
        · rw [hop] at hlit
          cases hlit
          simp only [or_true, if_true]
          exact Holder2.env harg hok_arg
      · intro t ht
        rw [hT]
        apply hvals_new v _ t ht
        rcases hvnew with rfl | ⟨param', arg', hlit, rfl⟩
        · exact Or.inl rfl
        · rw [hop] at hlit
          cases hlit
          exact Or.inr rfl
      · obtain ⟨tok, ht, ha⟩ := h.alpha.1 arg harg
        refine ⟨tok, ha, ?_⟩
        rw [hw]
        rcases hvnew with rfl | ⟨param', arg', hlit, rfl⟩
        · simp only [true_or, if_true]
          exact ht
        · rw [hop] at hlit
          cases hlit
          simp only [or_true, if_true]
          exact ht
    · rw [hop] at hm
      cases hm
    · refine Or.inl ⟨h.a.cells cc,
        Holder2.cell hR hpath hcell, ?_, ?_⟩
      · intro t ht
        rw [hT]
        apply sequential_cells_le_abstractStates hx
        rw [htransfer, ← ha_eq]
        exact ht
      · exact h.holder2_token_exists
          (Holder2.cell hR hpath hcell)
  · refine h.alphaAddress_of_cells_mono (s' := _) rfl rfl ?_ ?_
    · refine cells_le_next_of_transfer hx ha_eq ?_
      intro c t ht
      rw [htransfer, ← ha_eq]
      exact ht
    · intro w T hholder inst path hw
      cases hholder with
      | env hdefs hok =>
        rename_i v
        by_cases hvnew : v = x ∨ v = param
        · refine ⟨h.a.vals arg, ?_, fun t ht => hvals_new v hvnew t ht⟩
          show Holder p h.R s h.a
            ((fun y => if y = x ∨ y = param then s.env arg
              else s.env y) v) (h.a.vals arg)
          rcases hvnew with rfl | rfl <;>
            simp only [true_or, or_true, if_true]
          · exact Holder.env harg hok_arg
          · exact Holder.env harg hok_arg
        · have hvx : v ≠ x := fun hcon => hvnew (Or.inl hcon)
          have hvparam : v ≠ param := fun hcon => hvnew (Or.inr hcon)
          rcases hdefs with hdefs | rfl | rfl
          · refine ⟨h.a.vals v, ?_, fun t ht =>
              sequential_vals_le_abstractStates hx (by
                rw [htransfer]
                simp only [hvparam, if_false]
                unfold AState.setVal
                simp only [hvx, if_false]
                rw [← ha_eq]
                exact ht)⟩
            show Holder p h.R s h.a
              ((fun y => if y = x ∨ y = param then s.env arg
                else s.env y) v) (h.a.vals v)
            simp only [hvx, hvparam, or_false, if_false]
            exact Holder.env hdefs hok
          · exact absurd rfl hvx
          · exact absurd rfl hvparam
      | cell hR hpath hcell hload =>
        rename_i cc inst₀ path₀
        have hload_old : LoadableCell p h.R s inst₀ cc := by
          obtain ⟨r, known, hr, hdefs, henv, hRr, hobj⟩ := hload
          have hrx : r ≠ x := by
            intro hcon
            subst hcon
            rw [hop] at hr
            cases hr
          have hrparam : r ≠ param := by
            intro hcon
            subst hcon
            rw [hparam] at hr
            cases hr
          rcases hdefs with hdefs | rfl | rfl
          · refine ⟨r, known, hr, hdefs, ?_, hRr, hobj⟩
            simp only [hrx, hrparam, or_false, if_false] at henv
            exact henv
          · exact absurd rfl hrx
          · exact absurd rfl hrparam
        exact ⟨h.a.cells cc, Holder.cell hR hpath hcell hload_old,
          fun t ht => sequential_cells_le_abstractStates hx (by
            rw [htransfer, ← ha_eq]
            exact ht)⟩
      | frame hf hdefs hok =>
        rename_i f v
        exact ⟨_, Holder.frame hf hdefs hok, fun t ht => ht⟩
      | defer hd hdefs hr =>
        rename_i d v known
        exact ⟨_, Holder.defer hd hdefs hr, fun t ht => ht⟩
      | snap hdefs hm henv hdefs' hr =>
        rename_i m e v env defs known
        have hmx : m ≠ x := by
          intro hcon
          subst hcon
          rw [hop] at hm
          cases hm
        have hmparam : m ≠ param := by
          intro hcon
          subst hcon
          rw [hparam] at hm
          cases hm
        rcases hdefs with hdefs | rfl | rfl
        · have henv_old : s.env m = .closure e env defs := by
            simp only [hmx, hmparam, or_false, if_false] at henv
            exact henv
          exact ⟨_, Holder.snap hdefs hm henv_old hdefs' hr,
            fun t ht => ht⟩
        · exact absurd rfl hmx
        · exact absurd rfl hmparam
  · refine h.alphaRoot_of_cells_mono (s' := _) rfl rfl ?_ ?_
    · refine cells_le_next_of_transfer hx ha_eq ?_
      intro c t ht
      rw [htransfer, ← ha_eq]
      exact ht
    · intro r known inst hr hdefs henv
      have hrx : r ≠ x := by
        intro hcon
        subst hcon
        rw [hop] at hr
        cases hr
      have hrparam : r ≠ param := by
        intro hcon
        subst hcon
        rw [hparam] at hr
        cases hr
      rcases hdefs with hdefs | rfl | rfl
      · refine Or.inl ⟨hdefs, ?_⟩
        simp only [hrx, hrparam, or_false, if_false] at henv
        exact henv
      · exact absurd rfl hrx
      · exact absurd rfl hrparam
  · refine h.alphaCells_of_cells_mono (s' := _) rfl rfl ?_ ?_
    · refine cells_le_next_of_transfer hx ha_eq ?_
      intro c t ht
      rw [htransfer, ← ha_eq]
      exact ht
    · intro w T hholder inst path₀ hw
      refine Or.inl ?_
      cases hholder with
      | env hdefs hok =>
        rename_i v
        by_cases hvnew : v = x ∨ v = param
        · refine ⟨h.a.vals arg, ?_, fun t ht => hvals_new v hvnew t ht⟩
          show Holder2 p h.R s h.a
            ((fun y => if y = x ∨ y = param then s.env arg
              else s.env y) v) (h.a.vals arg)
          rcases hvnew with rfl | rfl <;>
            simp only [true_or, or_true, if_true]
          · exact Holder2.env harg hok_arg
          · exact Holder2.env harg hok_arg
        · have hvx : v ≠ x := fun hcon => hvnew (Or.inl hcon)
          have hvparam : v ≠ param := fun hcon => hvnew (Or.inr hcon)
          rcases hdefs with hdefs | rfl | rfl
          · refine ⟨h.a.vals v, ?_, fun t ht =>
              sequential_vals_le_abstractStates hx (by
                rw [htransfer]
                simp only [hvparam, if_false]
                unfold AState.setVal
                simp only [hvx, if_false]
                rw [← ha_eq]
                exact ht)⟩
            show Holder2 p h.R s h.a
              ((fun y => if y = x ∨ y = param then s.env arg
                else s.env y) v) (h.a.vals v)
            simp only [hvx, hvparam, or_false, if_false]
            exact Holder2.env hdefs hok
          · exact absurd rfl hvx
          · exact absurd rfl hvparam
      | cell hR hpath hcell =>
        rename_i cc inst₀ path₀
        exact ⟨h.a.cells cc, Holder2.cell hR hpath hcell,
          fun t ht => sequential_cells_le_abstractStates hx (by
            rw [htransfer, ← ha_eq]
            exact ht)⟩
      | frame hf hdefs hok =>
        rename_i f v
        exact ⟨_, Holder2.frame hf hdefs hok, fun t ht => ht⟩
      | defer hd hdefs hr =>
        rename_i d v known
        exact ⟨_, Holder2.defer hd hdefs hr, fun t ht => ht⟩
      | snap hdefs hm henv hdefs' hr =>
        rename_i m e v env defs known
        have hmx : m ≠ x := by
          intro hcon
          subst hcon
          rw [hop] at hm
          cases hm
        have hmparam : m ≠ param := by
          intro hcon
          subst hcon
          rw [hparam] at hm
          cases hm
        rcases hdefs with hdefs | rfl | rfl
        · have henv_old : s.env m = .closure e env defs := by
            simp only [hmx, hmparam, or_false, if_false] at henv
            exact henv
          exact ⟨_, Holder2.snap hdefs hm henv_old hdefs' hr,
            fun t ht => ht⟩
        · exact absurd rfl hmx
        · exact absurd rfl hmparam
  · refine h.alphaCellsToken_of_cells_mono rfl rfl ?_
    refine cells_le_next_of_transfer hx ha_eq ?_
    intro c t ht
    rw [htransfer, ← ha_eq]
    exact ht
  · exact h.execBefore_seqExec rfl rfl rfl
  · exact h.allocExec_seqExec
  · intro y inst hlatest
    exact h.latestRel y inst hlatest
  · intro r y hchain hstrong hdefs o henv
    obtain ⟨ei, recv, fresh, hcall⟩ := chainOrigin_call hchain
    have hrx : r ≠ x := by
      intro hcon
      subst hcon
      rw [hop] at hcall
      cases hcall
    have hrparam : r ≠ param := by
      intro hcon
      subst hcon
      rw [hparam] at hcall
      cases hcall
    rcases hdefs with hdefs | rfl | rfl
    · apply h.chainLatest r y hchain hstrong hdefs o
      simp only [hrx, hrparam, or_false, if_false] at henv
      exact henv
    · exact absurd rfl hrx
    · exact absurd rfl hrparam
  · exact h.exceptionGhost_seqExec rfl
  · exact h.exceptionGhost2_seqExec rfl

/-- A captured root is a root. -/
theorem capturedBy_root {p : Prog} {e v : Nat}
    (h : capturedBy p e v = true) :
    ∃ known, p.ops[v]? = some (.root known) := by
  unfold capturedBy at h
  rw [List.any_eq_true] at h
  obtain ⟨b, -, hb⟩ := h
  rw [List.any_eq_true] at hb
  obtain ⟨x, -, hx⟩ := hb
  cases hop : p.ops[x]? with
  | none => simp only [hop] at hx; cases hx
  | some op =>
    cases op with
    | load a =>
      simp only [hop] at hx
      cases hplace : p.place a with
      | none => simp only [hplace] at hx; cases hx
      | some P =>
        simp only [hplace, Option.any_some] at hx
        have hroot : P.root = v := by
          simpa using hx
        obtain ⟨r, path⟩ := P
        simp only [] at hroot
        subst hroot
        exact place_root_op hplace
    | store a w =>
      simp only [hop] at hx
      cases hplace : p.place a with
      | none => simp only [hplace] at hx; cases hx
      | some P =>
        simp only [hplace, Option.any_some] at hx
        have hroot : P.root = v := by
          simpa using hx
        obtain ⟨r, path⟩ := P
        simp only [] at hroot
        subst hroot
        exact place_root_op hplace
    | _ => simp only [hop] at hx; cases hx

/-- Making a closure preserves the invariant: the snapshot holds the
captured roots at their current addresses, and the closure value
itself is no concrete object. -/

theorem Inv.step_mkClosure {p : Prog} (hwf : p.wf = true)
    (hshape : Shape p) {s : CState} (h : Inv p s) {x e : Nat}
    (hx : (instrsOf p s.blk)[s.idx]? = some x)
    (hop : p.ops[x]? = some (.mkClosure e)) :
    ∃ h' : Inv p { s with
        idx := s.idx + 1,
        env := fun y => if y = x then
          .closure e
            (fun v => if capturedBy p e v then s.env v else .nil)
            (fun v => capturedBy p e v = true ∧ s.defs v)
          else s.env y,
        defs := fun y => s.defs y ∨ y = x },
      h'.R = h.R ∧ h'.ghost = h.ghost.seqExec (s.blk, s.idx) ∧
      h'.a = abstractStates p (s.blk, s.idx + 1) := by
  have ha_eq : h.a = abstractStates p (s.blk, s.idx) := by
    rcases h.alphaPoint with heq | ⟨hnone, -, -, -, -⟩
    · exact heq
    · rw [hx] at hnone
      cases hnone
  have htransfer : transfer p (abstractStates p (s.blk, s.idx)) x =
      (abstractStates p (s.blk, s.idx)).setVal x
        (fun t => t = .obj (.site x)) := by
    unfold transfer
    rw [hop]
  refine h.transport_sequential hwf hshape hx rfl rfl rfl rfl ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_

  · exact h.deferShape
  · intro d hd
    exact Or.inl hd
  · intro v hv
    exact Or.inl hv
  · intro v hv
    rcases hv with hv | rfl
    · exact Or.inl hv
    · exact Or.inr (Or.inl rfl)
  · intro v hvx _
    simp only [hvx, if_false]
  · refine prov_le_next_of_transfer hx ?_ ha_eq ?_
    · intro ei r fresh hcall
      rw [hop] at hcall
      cases hcall
    · intro o q hq
      rw [htransfer]
      unfold AState.setVal
      rw [← ha_eq]
      exact hq
  · intro o
    constructor <;> intro hfine <;> exact hfine
  · refine provAll_next_of_transfer hx ?_ ha_eq h.provAll
    intro ei r fresh hcall
    rw [hop] at hcall
    cases hcall
  · intro m e' hm hdefs
    by_cases hmx : m = x
    · subst hmx
      have he : e' = e := by
        rw [hm] at hop
        cases hop
        rfl
      subst he
      refine ⟨_, _, by dsimp only; rw [if_pos rfl], fun v hv => ?_⟩
      obtain ⟨hcap, hdefs_v⟩ := hv
      obtain ⟨known, hr⟩ := capturedBy_root hcap
      obtain ⟨inst, henv, hR⟩ := h.root_addr hwf hr hdefs_v
      refine ⟨hcap, Or.inl hdefs_v, known, inst, hr, ?_, hR⟩
      simp only [hcap, if_true]
      exact henv
    · rcases hdefs with hdefs | rfl
      · obtain ⟨env, defs, henv, hshape'⟩ :=
          h.snapShape m e' hm hdefs
        refine ⟨env, defs, ?_, fun v hv => ?_⟩
        · simp only [hmx, if_false]
          exact henv
        · obtain ⟨hcap, hdefsv, known, inst, hr, henvv, hR⟩ :=
            hshape' v hv
          exact ⟨hcap, Or.inl hdefsv, known, inst, hr, henvv, hR⟩
      · exact absurd rfl hmx
  · intro _
    constructor
    · intro b k hcon
      rw [hop] at hcon
      cases hcon
    · intro b ix hcon
      rw [hop] at hcon
      cases hcon
  · intro r known inst hr hdefs henv
    have hrx : r ≠ x := by
      intro hcon
      subst hcon
      rw [hop] at hr
      cases hr
    rcases hdefs with hdefs | rfl
    · apply h.rootRel r known inst hr hdefs
      simp only [hrx, if_false] at henv
      exact henv
    · exact absurd rfl hrx
  · intro v hvnew _
    rcases hvnew with rfl | ⟨param, arg, hlit, rfl⟩
    · refine ⟨.obj (.site v), ?_,
        sequential_vals_le_abstractStates hx ?_⟩
      · simp only [if_true]
        unfold ValToken
        exact hop
      · rw [htransfer]
        unfold AState.setVal
        simp
    · rw [hop] at hlit
      cases hlit
  · intro v hvnew
    apply sequential_defs_le_abstractStates hx
    rw [htransfer]
    unfold AState.setVal
    rcases hvnew with rfl | ⟨param, arg, hlit, rfl⟩
    · exact Or.inr rfl
    · rw [hop] at hlit
      cases hlit
  · intro w T hholder hcase
    rcases hcase with ⟨v, hvnew, hdefs, hw, hT⟩ |
      ⟨m, e', env, defs, v, known, rfl, hdefs, hm, henv, hdefs',
        hr, hw, hT⟩ |
      ⟨cc, inst, path, hT, hR, hpath, hcell, hload⟩
    · rcases hvnew with rfl | ⟨param, arg, hlit, rfl⟩
      · refine Or.inr ⟨?_, ?_⟩
        · intro except hsil o bobj hw' htok hval
          rw [hw] at hw'
          simp only [if_true] at hw'
          cases hw'
        · intro except hsil hnotsil o hw' hval hstrong
          rw [hw] at hw'
          simp only [if_true] at hw'
          cases hw'
      · rw [hop] at hlit
        cases hlit
    · rw [hop] at hm
      cases hm
      simp only [if_true] at henv
      cases henv
      obtain ⟨hcap, hdefs_v⟩ := hdefs'
      refine Or.inl ⟨h.a.vals v, ?_, ?_, ?_⟩
      · rw [hw]
        simp only [hcap, if_true]
        exact Holder.env hdefs_v
          (operandOK_derived (by
            unfold isDerivedOp
            simp only [hr]))
      · intro t ht
        rw [hT]
        have ht' : t = .addr ⟨rootObj v known, []⟩ := by
          have hk := h.vals_kind hwf ht
          unfold TokenKind at hk
          simp only [hr] at hk
          exact hk
        subst ht'
        apply (closed_abstractStates p (e, 0)).1
        show derivedVals p (abstractStates p (e, 0)) v _
        unfold derivedVals rootObj
        cases known <;> simp [hr]
      · obtain ⟨tok, ht, ha⟩ := h.alpha.1 v hdefs_v
        refine ⟨tok, ha, ?_⟩
        rw [hw]
        simp only [hcap, if_true]
        exact ht
    · have hload_old : LoadableCell p h.R s inst cc := by
        obtain ⟨r, known, hr, hdefs, henv, hRr, hobj⟩ := hload
        have hrx : r ≠ x := by
          intro hcon
          subst hcon
          rw [hop] at hr
          cases hr
        rcases hdefs with hdefs | rfl
        · refine ⟨r, known, hr, hdefs, ?_, hRr, hobj⟩
          simp only [hrx, if_false] at henv
          exact henv
        · exact absurd rfl hrx
      refine Or.inl ⟨h.a.cells cc,
        Holder.cell hR hpath hcell hload_old, ?_, ?_⟩
      · intro t ht
        rw [hT]
        apply sequential_cells_le_abstractStates hx
        rw [htransfer]
        unfold AState.setVal
        rw [← ha_eq]
        exact ht
      · exact h.holder_token_exists
          (Holder.cell hR hpath hcell hload_old)
  · intro w T hholder hcase
    rcases hcase with ⟨v, hvnew, hdefs, hw, hT⟩ |
      ⟨m, e', env, defs, v, known, rfl, hdefs, hm, henv, hdefs',
        hr, hw, hT⟩ |
      ⟨cc, inst, path, hT, hR, hpath, hcell⟩
    · rcases hvnew with rfl | ⟨param, arg, hlit, rfl⟩
      · refine Or.inr ⟨?_, ?_⟩
        · intro except hsil o bobj hw' htok hval
          rw [hw] at hw'
          simp only [if_true] at hw'
          cases hw'
        · intro except hsil hnotsil o hw' hval hstrong
          rw [hw] at hw'
          simp only [if_true] at hw'
          cases hw'
      · rw [hop] at hlit
        cases hlit
    · rw [hop] at hm
      cases hm
      simp only [if_true] at henv
      cases henv
      obtain ⟨hcap, hdefs_v⟩ := hdefs'
      refine Or.inl ⟨h.a.vals v, ?_, ?_, ?_⟩
      · rw [hw]
        simp only [hcap, if_true]
        exact Holder2.env hdefs_v
          (operandOK_derived (by
            unfold isDerivedOp
            simp only [hr]))
      · intro t ht
        rw [hT]
        have ht' : t = .addr ⟨rootObj v known, []⟩ := by
          have hk := h.vals_kind hwf ht
          unfold TokenKind at hk
          simp only [hr] at hk
          exact hk
        subst ht'
        apply (closed_abstractStates p (e, 0)).1
        show derivedVals p (abstractStates p (e, 0)) v _
        unfold derivedVals rootObj
        cases known <;> simp [hr]
      · obtain ⟨tok, ht, ha⟩ := h.alpha.1 v hdefs_v
        refine ⟨tok, ha, ?_⟩
        rw [hw]
        simp only [hcap, if_true]
        exact ht
    · refine Or.inl ⟨h.a.cells cc,
        Holder2.cell hR hpath hcell, ?_, ?_⟩
      · intro t ht
        rw [hT]
        apply sequential_cells_le_abstractStates hx
        rw [htransfer]
        unfold AState.setVal
        rw [← ha_eq]
        exact ht
      · exact h.holder2_token_exists
          (Holder2.cell hR hpath hcell)
  · refine h.alphaAddress_of_cells_mono
      (s' := _) rfl rfl ?_ ?_
    · refine cells_le_next_of_transfer hx ha_eq ?_
      intro c t ht
      rw [htransfer]
      unfold AState.setVal
      rw [← ha_eq]
      exact ht
    · intro w T hholder inst path hw
      cases hholder with
      | env hdefs hok =>
        rename_i v
        have hvx : v ≠ x := by
          intro hcon
          subst hcon
          simp only [if_true] at hw
          cases hw
        rcases hdefs with hdefs | rfl
        · refine ⟨h.a.vals v, ?_, fun t ht =>
            sequential_vals_le_abstractStates hx (by
              rw [htransfer]
              unfold AState.setVal
              simp only [hvx, if_false]
              rw [← ha_eq]
              exact ht)⟩
          simp only [hvx, if_false]
          exact Holder.env hdefs hok
        · exact absurd rfl hvx
      | cell hR hpath hcell hload =>
        rename_i cc inst₀ path₀
        have hload_old : LoadableCell p h.R s inst₀ cc := by
          obtain ⟨r, known, hr, hdefs, henv, hRr, hobj⟩ := hload
          have hrx : r ≠ x := by
            intro hcon
            subst hcon
            rw [hop] at hr
            cases hr
          rcases hdefs with hdefs | rfl
          · refine ⟨r, known, hr, hdefs, ?_, hRr, hobj⟩
            simp only [hrx, if_false] at henv
            exact henv
          · exact absurd rfl hrx
        exact ⟨h.a.cells cc, Holder.cell hR hpath hcell hload_old,
          fun t ht => sequential_cells_le_abstractStates hx (by
            rw [htransfer]
            unfold AState.setVal
            rw [← ha_eq]
            exact ht)⟩
      | frame hf hdefs hok =>
        rename_i f v
        exact ⟨_, Holder.frame hf hdefs hok, fun t ht => ht⟩
      | defer hd hdefs hr =>
        rename_i d v known
        exact ⟨_, Holder.defer hd hdefs hr, fun t ht => ht⟩
      | snap hdefs hm henv hdefs' hr =>
        rename_i m e' v env defs known
        by_cases hmx : m = x
        · subst hmx
          rw [hop] at hm
          cases hm
          simp only [if_true] at henv
          cases henv
          obtain ⟨hcap, hdefs_v⟩ := hdefs'
          refine ⟨h.a.vals v, ?_, ?_⟩
          · simp only [hcap, if_true]
            exact Holder.env hdefs_v
              (operandOK_derived (by
                unfold isDerivedOp
                simp only [hr]))
          · intro t ht
            have ht' : t = .addr ⟨rootObj v known, []⟩ := by
              have hk := h.vals_kind hwf ht
              unfold TokenKind at hk
              simp only [hr] at hk
              exact hk
            subst ht'
            apply (closed_abstractStates p (e, 0)).1
            show derivedVals p (abstractStates p (e, 0)) v _
            unfold derivedVals rootObj
            cases known <;> simp [hr]
        · rcases hdefs with hdefs | rfl
          · have henv_old : s.env m = .closure e' env defs := by
              simp only [hmx, if_false] at henv
              exact henv
            exact ⟨_, Holder.snap hdefs hm henv_old hdefs' hr,
              fun t ht => ht⟩
          · exact absurd rfl hmx
  · refine h.alphaRoot_of_cells_mono
      (s' := _) rfl rfl ?_ ?_
    · refine cells_le_next_of_transfer hx ha_eq ?_
      intro c t ht
      rw [htransfer]
      unfold AState.setVal
      rw [← ha_eq]
      exact ht
    · intro r known inst hr hdefs henv
      have hrx : r ≠ x := by
        intro hcon
        subst hcon
        rw [hop] at hr
        cases hr
      rcases hdefs with hdefs | rfl
      · refine Or.inl ⟨hdefs, ?_⟩
        simp only [hrx, if_false] at henv
        exact henv
      · exact absurd rfl hrx
  · refine h.alphaCells_of_cells_mono
      (s' := _) rfl rfl ?_ ?_
    · refine cells_le_next_of_transfer hx ha_eq ?_
      intro c t ht
      rw [htransfer]
      unfold AState.setVal
      rw [← ha_eq]
      exact ht
    · intro w T hholder inst path₀ hw
      refine Or.inl ?_
      cases hholder with
      | env hdefs hok =>
        rename_i v
        have hvx : v ≠ x := by
          intro hcon
          subst hcon
          simp only [if_true] at hw
          cases hw
        rcases hdefs with hdefs | rfl
        · refine ⟨h.a.vals v, ?_, fun t ht =>
            sequential_vals_le_abstractStates hx (by
              rw [htransfer]
              unfold AState.setVal
              simp only [hvx, if_false]
              rw [← ha_eq]
              exact ht)⟩
          simp only [hvx, if_false]
          exact Holder2.env hdefs hok
        · exact absurd rfl hvx
      | cell hR hpath hcell =>
        rename_i cc inst₀ path₀
        exact ⟨h.a.cells cc, Holder2.cell hR hpath hcell,
          fun t ht => sequential_cells_le_abstractStates hx (by
            rw [htransfer]
            unfold AState.setVal
            rw [← ha_eq]
            exact ht)⟩
      | frame hf hdefs hok =>
        rename_i f v
        exact ⟨_, Holder2.frame hf hdefs hok, fun t ht => ht⟩
      | defer hd hdefs hr =>
        rename_i d v known
        exact ⟨_, Holder2.defer hd hdefs hr, fun t ht => ht⟩
      | snap hdefs hm henv hdefs' hr =>
        rename_i m e' v env defs known
        by_cases hmx : m = x
        · subst hmx
          rw [hop] at hm
          cases hm
          simp only [if_true] at henv
          cases henv
          obtain ⟨hcap, hdefs_v⟩ := hdefs'
          refine ⟨h.a.vals v, ?_, ?_⟩
          · simp only [hcap, if_true]
            exact Holder2.env hdefs_v
              (operandOK_derived (by
                unfold isDerivedOp
                simp only [hr]))
          · intro t ht
            have ht' : t = .addr ⟨rootObj v known, []⟩ := by
              have hk := h.vals_kind hwf ht
              unfold TokenKind at hk
              simp only [hr] at hk
              exact hk
            subst ht'
            apply (closed_abstractStates p (e, 0)).1
            show derivedVals p (abstractStates p (e, 0)) v _
            unfold derivedVals rootObj
            cases known <;> simp [hr]
        · rcases hdefs with hdefs | rfl
          · have henv_old : s.env m = .closure e' env defs := by
              simp only [hmx, if_false] at henv
              exact henv
            exact ⟨_, Holder2.snap hdefs hm henv_old hdefs' hr,
              fun t ht => ht⟩
          · exact absurd rfl hmx
  · refine h.alphaCellsToken_of_cells_mono rfl rfl ?_
    refine cells_le_next_of_transfer hx ha_eq ?_
    intro c t ht
    rw [htransfer, ← ha_eq]
    exact ht
  · exact h.execBefore_seqExec rfl rfl rfl
  · exact h.allocExec_seqExec
  · intro y inst hlatest
    exact h.latestRel y inst hlatest
  · intro r y hchain hstrong hdefs o henv
    obtain ⟨ei, recv, fresh, hcall⟩ := chainOrigin_call hchain
    have hrx : r ≠ x := by
      intro hcon
      subst hcon
      rw [hop] at hcall
      cases hcall
    rcases hdefs with hdefs | rfl
    · apply h.chainLatest r y hchain hstrong hdefs o
      simp only [hrx, if_false] at henv
      exact henv
    · exact absurd rfl hrx
  · exact h.exceptionGhost_seqExec rfl
  · exact h.exceptionGhost2_seqExec rfl

/-- Deferring a closure preserves the invariant: the deferred
snapshot is the closure's snapshot, already held by the closure
value. -/

theorem Inv.step_deferFn {p : Prog} (hwf : p.wf = true)
    (hshape : Shape p) {s : CState} (h : Inv p s)
    {x e m : Nat} {env : Nat → CVal} {defs : Nat → Prop}
    (hx : (instrsOf p s.blk)[s.idx]? = some x)
    (hop : p.ops[x]? = some (.deferFn e))
    (hdefs_m : s.defs m)
    (hm : p.ops[m]? = some (.mkClosure e))
    (henv_m : s.env m = .closure e env defs) :
    ∃ h' : Inv p { s with
        idx := s.idx + 1,
        defers := (e, env, defs) :: s.defers },
      h'.R = h.R ∧ h'.ghost = h.ghost.seqExec (s.blk, s.idx) ∧
      h'.a = abstractStates p (s.blk, s.idx + 1) := by
  have ha_eq : h.a = abstractStates p (s.blk, s.idx) := by
    rcases h.alphaPoint with heq | ⟨hnone, -, -, -, -⟩
    · exact heq
    · rw [hx] at hnone
      cases hnone
  have htransfer : transfer p (abstractStates p (s.blk, s.idx)) x =
      { abstractStates p (s.blk, s.idx) with
        defs := fun y =>
          (abstractStates p (s.blk, s.idx)).defs y ∨ y = x } := by
    unfold transfer
    rw [hop]
  have hmx : m ≠ x := by
    intro hcon
    subst hcon
    rw [hop] at hm
    cases hm
  refine h.transport_sequential hwf hshape hx rfl rfl rfl rfl ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_

  · intro d hd
    rcases List.mem_cons.mp hd with rfl | hd_old
    · obtain ⟨env', defs', henv', hshape'⟩ :=
        h.snapShape m e hm hdefs_m
      rw [henv_m] at henv'
      cases henv'
      refine ⟨m, hm, ⟨s.blk, s.idx, x, hx, hop⟩, ?_⟩
      intro v hv
      obtain ⟨hcap, -, known, inst, hr, henv_v, hR⟩ :=
        hshape' v hv
      exact ⟨hcap, known, inst, hr, henv_v, hR⟩
    · exact h.deferShape d hd_old
  · intro d hd
    rcases List.mem_cons.mp hd with rfl | hd_old
    · exact Or.inr ⟨m, hmx, hm, hdefs_m, henv_m⟩
    · exact Or.inl hd_old
  · intro v hv
    exact hv
  · intro v hv
    exact Or.inl hv
  · intro v hvx _
    rfl
  · refine prov_le_next_of_transfer hx ?_ ha_eq ?_
    · intro ei r fresh hcall
      rw [hop] at hcall
      cases hcall
    · intro o q hq
      rw [htransfer]
      rw [← ha_eq]
      exact hq
  · intro o
    constructor <;> intro hfine <;> exact hfine
  · refine provAll_next_of_transfer hx ?_ ha_eq h.provAll
    intro ei r fresh hcall
    rw [hop] at hcall
    cases hcall
  · intro m' e' hm' hdefs
    exact h.snapShape m' e' hm' hdefs
  · intro _
    constructor
    · intro b k hcon
      rw [hop] at hcon
      cases hcon
    · intro b ix hcon
      rw [hop] at hcon
      cases hcon
  · intro r known inst hr hdefs henv
    exact h.rootRel r known inst hr hdefs henv
  · intro v hvnew hdefs
    rcases hvnew with rfl | ⟨param, arg, hlit, rfl⟩
    · obtain ⟨t, ht, ha⟩ := h.alpha.1 v hdefs
      refine ⟨t, ht, sequential_vals_le_abstractStates hx ?_⟩
      rw [htransfer, ← ha_eq]
      exact ha
    · rw [hop] at hlit
      cases hlit
  · intro v hvnew
    apply sequential_defs_le_abstractStates hx
    rw [htransfer]
    rcases hvnew with rfl | ⟨param, arg, hlit, rfl⟩
    · exact Or.inr rfl
    · rw [hop] at hlit
      cases hlit
  · intro w T hholder hcase
    rcases hcase with ⟨v, hvnew, hdefs, hw, hT⟩ |
      ⟨m', e', env', defs', v, known, rfl, hdefs, hm', henv,
        hdefs', hr, hw, hT⟩ |
      ⟨cc, inst, path, hT, hR, hpath, hcell, hload⟩
    · rcases hvnew with rfl | ⟨param, arg, hlit, rfl⟩
      · obtain ⟨tok, ht, ha⟩ := h.alpha.1 v hdefs
        refine Or.inl ⟨h.a.vals v, ?_, ?_, tok, ha, ?_⟩
        · rw [hw]
          exact Holder.env hdefs (operandOK_of_mem_instr hshape h.pointValid.1 (List.mem_of_getElem? hx))
        · intro t ht'
          rw [hT]
          apply sequential_vals_le_abstractStates hx
          rw [htransfer, ← ha_eq]
          exact ht'
        · rw [hw]
          exact ht
      · rw [hop] at hlit
        cases hlit
    · rw [hop] at hm'
      cases hm'
    · refine Or.inl ⟨h.a.cells cc,
        Holder.cell hR hpath hcell hload, ?_, ?_⟩
      · intro t ht
        rw [hT]
        apply sequential_cells_le_abstractStates hx
        rw [htransfer, ← ha_eq]
        exact ht
      · exact h.holder_token_exists
          (Holder.cell hR hpath hcell hload)
  · intro w T hholder hcase
    rcases hcase with ⟨v, hvnew, hdefs, hw, hT⟩ |
      ⟨m', e', env', defs', v, known, rfl, hdefs, hm', henv,
        hdefs', hr, hw, hT⟩ |
      ⟨cc, inst, path, hT, hR, hpath, hcell⟩
    · rcases hvnew with rfl | ⟨param, arg, hlit, rfl⟩
      · obtain ⟨tok, ht, ha⟩ := h.alpha.1 v hdefs
        refine Or.inl ⟨h.a.vals v, ?_, ?_, tok, ha, ?_⟩
        · rw [hw]
          exact Holder2.env hdefs (operandOK_of_mem_instr hshape h.pointValid.1 (List.mem_of_getElem? hx))
        · intro t ht'
          rw [hT]
          apply sequential_vals_le_abstractStates hx
          rw [htransfer, ← ha_eq]
          exact ht'
        · rw [hw]
          exact ht
      · rw [hop] at hlit
        cases hlit
    · rw [hop] at hm'
      cases hm'
    · refine Or.inl ⟨h.a.cells cc,
        Holder2.cell hR hpath hcell, ?_, ?_⟩
      · intro t ht
        rw [hT]
        apply sequential_cells_le_abstractStates hx
        rw [htransfer, ← ha_eq]
        exact ht
      · exact h.holder2_token_exists
          (Holder2.cell hR hpath hcell)
  · refine h.alphaAddress_of_cells_mono
      (s' := _) rfl rfl ?_ ?_
    · refine cells_le_next_of_transfer hx ha_eq ?_
      intro c t ht
      rw [htransfer, ← ha_eq]
      exact ht
    · intro w T hholder inst path hw
      cases hholder with
      | env hdefs hok =>
        rename_i v
        refine ⟨h.a.vals v, ?_, fun t ht =>
          sequential_vals_le_abstractStates hx (by
            rw [htransfer, ← ha_eq]
            exact ht)⟩
        exact Holder.env hdefs hok
      | cell hR hpath hcell hload =>
        rename_i cc inst₀ path₀
        exact ⟨h.a.cells cc, Holder.cell hR hpath hcell hload,
          fun t ht => sequential_cells_le_abstractStates hx (by
            rw [htransfer, ← ha_eq]
            exact ht)⟩
      | frame hf hdefs hok =>
        rename_i f v
        exact ⟨_, Holder.frame hf hdefs hok, fun t ht => ht⟩
      | defer hd hdefs hr =>
        rename_i d v known
        rcases List.mem_cons.mp hd with rfl | hd_old
        · exact ⟨_, Holder.snap hdefs_m hm henv_m hdefs hr,
            fun t ht => ht⟩
        · exact ⟨_, Holder.defer hd_old hdefs hr, fun t ht => ht⟩
      | snap hdefs hm' henv hdefs' hr =>
        rename_i m' e' v env' defs' known
        exact ⟨_, Holder.snap hdefs hm' henv hdefs' hr,
          fun t ht => ht⟩
  · refine h.alphaRoot_of_cells_mono
      (s' := _) rfl rfl ?_ ?_
    · refine cells_le_next_of_transfer hx ha_eq ?_
      intro c t ht
      rw [htransfer, ← ha_eq]
      exact ht
    · intro r known inst hr hdefs henv
      exact Or.inl ⟨hdefs, henv⟩
  · refine h.alphaCells_of_cells_mono
      (s' := _) rfl rfl ?_ ?_
    · refine cells_le_next_of_transfer hx ha_eq ?_
      intro c t ht
      rw [htransfer, ← ha_eq]
      exact ht
    · intro w T hholder inst path₀ hw
      refine Or.inl ?_
      cases hholder with
      | env hdefs hok =>
        rename_i v
        refine ⟨h.a.vals v, ?_, fun t ht =>
          sequential_vals_le_abstractStates hx (by
            rw [htransfer, ← ha_eq]
            exact ht)⟩
        exact Holder2.env hdefs hok
      | cell hR hpath hcell =>
        rename_i cc inst₀ path₀
        exact ⟨h.a.cells cc, Holder2.cell hR hpath hcell,
          fun t ht => sequential_cells_le_abstractStates hx (by
            rw [htransfer, ← ha_eq]
            exact ht)⟩
      | frame hf hdefs hok =>
        rename_i f v
        exact ⟨_, Holder2.frame hf hdefs hok, fun t ht => ht⟩
      | defer hd hdefs hr =>
        rename_i d v known
        rcases List.mem_cons.mp hd with rfl | hd_old
        · exact ⟨_, Holder2.snap hdefs_m hm henv_m hdefs hr,
            fun t ht => ht⟩
        · exact ⟨_, Holder2.defer hd_old hdefs hr, fun t ht => ht⟩
      | snap hdefs hm' henv hdefs' hr =>
        rename_i m' e' v env' defs' known
        exact ⟨_, Holder2.snap hdefs hm' henv hdefs' hr,
          fun t ht => ht⟩
  · refine h.alphaCellsToken_of_cells_mono rfl rfl ?_
    refine cells_le_next_of_transfer hx ha_eq ?_
    intro c t ht
    rw [htransfer, ← ha_eq]
    exact ht
  · exact h.execBefore_seqExec rfl rfl rfl
  · exact h.allocExec_seqExec
  · intro y inst hlatest
    exact h.latestRel y inst hlatest
  · intro r y hchain hstrong hdefs o henv
    exact h.chainLatest r y hchain hstrong hdefs o henv
  · exact h.exceptionGhost_seqExec rfl
  · exact h.exceptionGhost2_seqExec rfl

/-- The place a load or store address names, from well-formedness. -/
theorem place_of_load {p : Prog} (hwf : p.wf = true)
    {x a : Nat} (hop : p.ops[x]? = some (.load a)) :
    ∃ r path, p.place a = some ⟨r, path⟩ := by
  have hm := Prog.wf_mem hwf
  unfold Prog.wfMem at hm
  simp only [Bool.and_eq_true] at hm
  have hlt : x < p.ops.length := (List.getElem?_eq_some_iff.1 hop).1
  have hmem : p.ops[x] ∈ p.ops := List.getElem_mem hlt
  have hplace : (p.place a).isSome = true := by
    have h1 := List.all_eq_true.1 hm.1.1.1 _ hmem
    have hx : p.ops[x] = .load a := by
      have h2 := List.getElem?_eq_getElem hlt
      rw [hop] at h2
      exact Option.some.inj h2.symm
    rw [hx] at h1
    exact h1
  cases hp : p.place a with
  | none => simp [hp] at hplace
  | some place =>
    obtain ⟨r, path⟩ := place
    exact ⟨r, path, rfl⟩

theorem place_of_store {p : Prog} (hwf : p.wf = true)
    {x a v : Nat} (hop : p.ops[x]? = some (.store a v)) :
    ∃ r path, p.place a = some ⟨r, path⟩ := by
  have hm := Prog.wf_mem hwf
  unfold Prog.wfMem at hm
  simp only [Bool.and_eq_true] at hm
  have hlt : x < p.ops.length := (List.getElem?_eq_some_iff.1 hop).1
  have hmem : p.ops[x] ∈ p.ops := List.getElem_mem hlt
  have hplace : (p.place a).isSome = true := by
    have h1 := List.all_eq_true.1 hm.1.1.1 _ hmem
    have hx : p.ops[x] = .store a v := by
      have h2 := List.getElem?_eq_getElem hlt
      rw [hop] at h2
      exact Option.some.inj h2.symm
    rw [hx] at h1
    exact h1
  cases hp : p.place a with
  | none => simp [hp] at hplace
  | some place =>
    obtain ⟨r, path⟩ := place
    exact ⟨r, path, rfl⟩

/-- Loading through an address preserves the invariant: the loaded
value is the cell's value, whose tokens the load joins. -/

theorem Inv.step_load {p : Prog} (hwf : p.wf = true)
    (hshape : Shape p) {s : CState} (h : Inv p s)
    {x a : Nat} {c : CCell}
    (hx : (instrsOf p s.blk)[s.idx]? = some x)
    (hop : p.ops[x]? = some (.load a))
    (heval : EvalAddr p s a c) :
    ∃ h' : Inv p { s with
        idx := s.idx + 1,
        env := fun y => if y = x then (s.cells c).getD .nil
          else s.env y,
        defs := fun y => s.defs y ∨ y = x },
      h'.R = h.R ∧ h'.ghost = h.ghost.seqExec (s.blk, s.idx) ∧
      h'.a = abstractStates p (s.blk, s.idx + 1) := by
  have ha_eq : h.a = abstractStates p (s.blk, s.idx) := by
    rcases h.alphaPoint with heq | ⟨hnone, -, -, -, -⟩
    · exact heq
    · rw [hx] at hnone
      cases hnone
  obtain ⟨r, path, hplace⟩ := place_of_load hwf hop
  obtain ⟨known, hr, hdefs_r, henv_r, hcorr⟩ :=
    heval.place_of_place hplace
  have hR : h.R c.1 (rootObj r known) :=
    h.rootRel r known c.1 hr hdefs_r henv_r
  have haddr_tok : h.a.vals a (.addr ⟨rootObj r known, path⟩) := by
    rw [ha_eq]
    unfold rootObj
    exact place_addr_token (closed_abstractStates p (s.blk, s.idx))
      hplace hr
  have hread := h.alpha.2.2.2.2.1 r known c.1 hr hdefs_r henv_r hR
    c.2 path hcorr
  have htransfer : transfer p (abstractStates p (s.blk, s.idx)) x =
      ((abstractStates p (s.blk, s.idx)).setVal x
        (loadTokens (abstractStates p (s.blk, s.idx))
          ((abstractStates p (s.blk, s.idx)).vals a))).setCtx x
        (fun k => k = .other) := by
    unfold transfer
    rw [hop]
  have hload_tok : ∀ t, h.a.cells ⟨rootObj r known, path⟩ t →
      (abstractStates p (s.blk, s.idx + 1)).vals x t := by
    intro t ht
    apply sequential_vals_le_abstractStates hx
    rw [htransfer]
    unfold AState.setCtx AState.setVal loadTokens
    simp only [if_true]
    exact Or.inl ⟨⟨rootObj r known, path⟩, by
      rw [← ha_eq]; exact haddr_tok, by
      rw [← ha_eq]; exact ht⟩
  refine h.transport_sequential hwf hshape hx rfl rfl rfl rfl ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_

  · exact h.deferShape
  · intro d hd
    exact Or.inl hd
  · intro v hv
    exact Or.inl hv
  · intro v hv
    rcases hv with hv | rfl
    · exact Or.inl hv
    · exact Or.inr (Or.inl rfl)
  · intro v hvx _
    simp only [hvx, if_false]
  · refine prov_le_next_of_transfer hx ?_ ha_eq ?_
    · intro ei recv fresh hcall
      rw [hop] at hcall
      cases hcall
    · intro o q hq
      rw [htransfer]
      unfold AState.setCtx AState.setVal
      rw [← ha_eq]
      exact hq
  · intro o
    constructor <;> intro hfine <;> exact hfine
  · refine provAll_next_of_transfer hx ?_ ha_eq h.provAll
    intro ei recv fresh hcall
    rw [hop] at hcall
    cases hcall
  · intro m e hm hdefs
    have hmx : m ≠ x := by
      intro hcon
      subst hcon
      rw [hop] at hm
      cases hm
    rcases hdefs with hdefs | rfl
    · obtain ⟨env, defs, henv, hshape'⟩ := h.snapShape m e hm hdefs
      refine ⟨env, defs, ?_, fun v hv => ?_⟩
      · simp only [hmx, if_false]
        exact henv
      · obtain ⟨hcap, hdefsv, known', inst, hr', henvv, hR'⟩ :=
          hshape' v hv
        exact ⟨hcap, Or.inl hdefsv, known', inst, hr', henvv, hR'⟩
    · exact absurd rfl hmx
  · intro _
    constructor
    · intro b k hcon
      rw [hop] at hcon
      cases hcon
    · intro b ix hcon
      rw [hop] at hcon
      cases hcon
  · intro r' known' inst hr' hdefs henv
    have hrx : r' ≠ x := by
      intro hcon
      subst hcon
      rw [hop] at hr'
      cases hr'
    rcases hdefs with hdefs | rfl
    · apply h.rootRel r' known' inst hr' hdefs
      simp only [hrx, if_false] at henv
      exact henv
    · exact absurd rfl hrx
  · intro v hvnew _
    rcases hvnew with rfl | ⟨param, arg, hlit, rfl⟩
    · cases hcell : s.cells c with
      | some w =>
        obtain ⟨t, ht, ha⟩ := hread.1 w hcell
        refine ⟨t, ?_, hload_tok t ha⟩
        simp only [if_true, hcell, Option.getD_some]
        exact ht
      | none =>
        rcases hread.2 hcell with ha | ha
        · refine ⟨.nil, ?_, hload_tok .nil ha⟩
          simp only [if_true, hcell, Option.getD_none]
          trivial
        · refine ⟨.unknown, ?_, hload_tok .unknown ha⟩
          simp only [if_true, hcell, Option.getD_none]
          trivial
    · rw [hop] at hlit
      cases hlit
  · intro v hvnew
    apply sequential_defs_le_abstractStates hx
    rw [htransfer]
    unfold AState.setCtx AState.setVal
    rcases hvnew with rfl | ⟨param, arg, hlit, rfl⟩
    · exact Or.inr rfl
    · rw [hop] at hlit
      cases hlit
  · intro w T hholder hcase
    rcases hcase with ⟨v, hvnew, hdefs, hw, hT⟩ |
      ⟨m, e, env, defs, v, known', rfl, hdefs, hm, henv, hdefs',
        hr', hw, hT⟩ |
      ⟨cc, inst, path', hT, hR', hpath, hcell, hload⟩
    · rcases hvnew with rfl | ⟨param, arg, hlit, rfl⟩
      · cases hcell : s.cells c with
        | some w' =>
          have hw' : w = w' := by
            rw [hw]
            simp only [if_true, hcell, Option.getD_some]
          subst hw'
          refine Or.inl ⟨h.a.cells ⟨rootObj r known, path⟩,
            Holder.cell hR hcorr hcell
              ⟨r, known, hr, hdefs_r, henv_r, hR, rfl⟩, ?_, ?_⟩
          · intro t ht
            rw [hT]
            exact hload_tok t ht
          · obtain ⟨t, ht, ha⟩ := hread.1 w hcell
            exact ⟨t, ha, ht⟩
        | none =>
          refine Or.inr ⟨?_, ?_⟩
          · intro except hsil o bobj hw' htok hval
            rw [hw] at hw'
            simp only [if_true, hcell, Option.getD_none] at hw'
            cases hw'
          · intro except hsil hnotsil o hw' hval hstrong
            rw [hw] at hw'
            simp only [if_true, hcell, Option.getD_none] at hw'
            cases hw'
      · rw [hop] at hlit
        cases hlit
    · rw [hop] at hm
      cases hm
    · have hload_old : LoadableCell p h.R s inst cc := by
        obtain ⟨r', known', hr', hdefs, henv, hRr, hobj⟩ := hload
        have hrx : r' ≠ x := by
          intro hcon
          subst hcon
          rw [hop] at hr'
          cases hr'
        rcases hdefs with hdefs | rfl
        · refine ⟨r', known', hr', hdefs, ?_, hRr, hobj⟩
          simp only [hrx, if_false] at henv
          exact henv
        · exact absurd rfl hrx
      refine Or.inl ⟨h.a.cells cc,
        Holder.cell hR' hpath hcell hload_old, ?_, ?_⟩
      · intro t ht
        rw [hT]
        apply sequential_cells_le_abstractStates hx
        rw [htransfer]
        unfold AState.setCtx AState.setVal
        rw [← ha_eq]
        exact ht
      · exact h.holder_token_exists
          (Holder.cell hR' hpath hcell hload_old)
  · intro w T hholder hcase
    rcases hcase with ⟨v, hvnew, hdefs, hw, hT⟩ |
      ⟨m, e, env, defs, v, known', rfl, hdefs, hm, henv, hdefs',
        hr', hw, hT⟩ |
      ⟨cc, inst, path', hT, hR', hpath, hcell⟩
    · rcases hvnew with rfl | ⟨param, arg, hlit, rfl⟩
      · cases hcell : s.cells c with
        | some w' =>
          have hw' : w = w' := by
            rw [hw]
            simp only [if_true, hcell, Option.getD_some]
          subst hw'
          refine Or.inl ⟨h.a.cells ⟨rootObj r known, path⟩,
            Holder2.cell hR hcorr hcell, ?_, ?_⟩
          · intro t ht
            rw [hT]
            exact hload_tok t ht
          · obtain ⟨t, ht, ha⟩ := hread.1 w hcell
            exact ⟨t, ha, ht⟩
        | none =>
          refine Or.inr ⟨?_, ?_⟩
          · intro except hsil o bobj hw' htok hval
            rw [hw] at hw'
            simp only [if_true, hcell, Option.getD_none] at hw'
            cases hw'
          · intro except hsil hnotsil o hw' hval hstrong
            rw [hw] at hw'
            simp only [if_true, hcell, Option.getD_none] at hw'
            cases hw'
      · rw [hop] at hlit
        cases hlit
    · rw [hop] at hm
      cases hm
    · refine Or.inl ⟨h.a.cells cc,
        Holder2.cell hR' hpath hcell, ?_, ?_⟩
      · intro t ht
        rw [hT]
        apply sequential_cells_le_abstractStates hx
        rw [htransfer]
        unfold AState.setCtx AState.setVal
        rw [← ha_eq]
        exact ht
      · exact h.holder2_token_exists
          (Holder2.cell hR' hpath hcell)
  · refine h.alphaAddress_of_cells_mono
      (s' := _) rfl rfl ?_ ?_
    · refine cells_le_next_of_transfer hx ha_eq ?_
      intro cc t ht
      rw [htransfer]
      unfold AState.setCtx AState.setVal
      rw [← ha_eq]
      exact ht
    · intro w T hholder inst path' hw
      cases hholder with
      | env hdefs hok =>
        rename_i v
        by_cases hvx : v = x
        · subst hvx
          cases hcell : s.cells c with
          | some w' =>
            have hw' : w' = .addr inst path' := by
              have hw2 := hw
              simp only [if_true, hcell, Option.getD_some] at hw2
              exact hw2
            refine ⟨h.a.cells ⟨rootObj r known, path⟩, ?_, ?_⟩
            · simp only [if_true, hcell, Option.getD_some]
              exact Holder.cell hR hcorr hcell
                ⟨r, known, hr, hdefs_r, henv_r, hR, rfl⟩
            · intro t ht
              exact hload_tok t ht
          | none =>
            simp only [if_true, hcell, Option.getD_none] at hw
            cases hw
        · rcases hdefs with hdefs | rfl
          · refine ⟨h.a.vals v, ?_, fun t ht =>
              sequential_vals_le_abstractStates hx (by
                rw [htransfer]
                unfold AState.setCtx AState.setVal
                simp only [hvx, if_false]
                rw [← ha_eq]
                exact ht)⟩
            simp only [hvx, if_false]
            exact Holder.env hdefs hok
          · exact absurd rfl hvx
      | cell hR' hpath hcell hload =>
        rename_i cc inst₀ path₀
        have hload_old : LoadableCell p h.R s inst₀ cc := by
          obtain ⟨r', known', hr', hdefs, henv, hRr, hobj⟩ := hload
          have hrx : r' ≠ x := by
            intro hcon
            subst hcon
            rw [hop] at hr'
            cases hr'
          rcases hdefs with hdefs | rfl
          · refine ⟨r', known', hr', hdefs, ?_, hRr, hobj⟩
            simp only [hrx, if_false] at henv
            exact henv
          · exact absurd rfl hrx
        exact ⟨h.a.cells cc, Holder.cell hR' hpath hcell hload_old,
          fun t ht => sequential_cells_le_abstractStates hx (by
            rw [htransfer]
            unfold AState.setCtx AState.setVal
            rw [← ha_eq]
            exact ht)⟩
      | frame hf hdefs hok =>
        rename_i f v
        exact ⟨_, Holder.frame hf hdefs hok, fun t ht => ht⟩
      | defer hd hdefs hr' =>
        rename_i d v known'
        exact ⟨_, Holder.defer hd hdefs hr', fun t ht => ht⟩
      | snap hdefs hm henv hdefs' hr' =>
        rename_i m e v env defs known'
        have hmx : m ≠ x := by
          intro hcon
          subst hcon
          rw [hop] at hm
          cases hm
        rcases hdefs with hdefs | rfl
        · have henv_old : s.env m = .closure e env defs := by
            simp only [hmx, if_false] at henv
            exact henv
          exact ⟨_, Holder.snap hdefs hm henv_old hdefs' hr',
            fun t ht => ht⟩
        · exact absurd rfl hmx
  · refine h.alphaRoot_of_cells_mono
      (s' := _) rfl rfl ?_ ?_
    · refine cells_le_next_of_transfer hx ha_eq ?_
      intro cc t ht
      rw [htransfer]
      unfold AState.setCtx AState.setVal
      rw [← ha_eq]
      exact ht
    · intro r' known' inst hr' hdefs henv
      have hrx : r' ≠ x := by
        intro hcon
        subst hcon
        rw [hop] at hr'
        cases hr'
      rcases hdefs with hdefs | rfl
      · refine Or.inl ⟨hdefs, ?_⟩
        simp only [hrx, if_false] at henv
        exact henv
      · exact absurd rfl hrx
  · refine h.alphaCells_of_cells_mono
      (s' := _) rfl rfl ?_ ?_
    · refine cells_le_next_of_transfer hx ha_eq ?_
      intro cc t ht
      rw [htransfer]
      unfold AState.setCtx AState.setVal
      rw [← ha_eq]
      exact ht
    · intro w T hholder inst path₀ hw
      refine Or.inl ?_
      cases hholder with
      | env hdefs hok =>
        rename_i v
        by_cases hvx : v = x
        · subst hvx
          cases hcell : s.cells c with
          | some w' =>
            have hw' : w' = .addr inst path₀ := by
              have hw2 := hw
              simp only [if_true, hcell, Option.getD_some] at hw2
              exact hw2
            refine ⟨h.a.cells ⟨rootObj r known, path⟩, ?_, ?_⟩
            · simp only [if_true, hcell, Option.getD_some]
              exact Holder2.cell hR hcorr hcell
            · intro t ht
              exact hload_tok t ht
          | none =>
            simp only [if_true, hcell, Option.getD_none] at hw
            cases hw
        · rcases hdefs with hdefs | rfl
          · refine ⟨h.a.vals v, ?_, fun t ht =>
              sequential_vals_le_abstractStates hx (by
                rw [htransfer]
                unfold AState.setCtx AState.setVal
                simp only [hvx, if_false]
                rw [← ha_eq]
                exact ht)⟩
            simp only [hvx, if_false]
            exact Holder2.env hdefs hok
          · exact absurd rfl hvx
      | cell hR' hpath hcell =>
        rename_i cc inst₀ path₀
        exact ⟨h.a.cells cc, Holder2.cell hR' hpath hcell,
          fun t ht => sequential_cells_le_abstractStates hx (by
            rw [htransfer]
            unfold AState.setCtx AState.setVal
            rw [← ha_eq]
            exact ht)⟩
      | frame hf hdefs hok =>
        rename_i f v
        exact ⟨_, Holder2.frame hf hdefs hok, fun t ht => ht⟩
      | defer hd hdefs hr' =>
        rename_i d v known'
        exact ⟨_, Holder2.defer hd hdefs hr', fun t ht => ht⟩
      | snap hdefs hm henv hdefs' hr' =>
        rename_i m e v env defs known'
        have hmx : m ≠ x := by
          intro hcon
          subst hcon
          rw [hop] at hm
          cases hm
        rcases hdefs with hdefs | rfl
        · have henv_old : s.env m = .closure e env defs := by
            simp only [hmx, if_false] at henv
            exact henv
          exact ⟨_, Holder2.snap hdefs hm henv_old hdefs' hr',
            fun t ht => ht⟩
        · exact absurd rfl hmx
  · refine h.alphaCellsToken_of_cells_mono rfl rfl ?_
    refine cells_le_next_of_transfer hx ha_eq ?_
    intro c t ht
    rw [htransfer, ← ha_eq]
    exact ht
  · exact h.execBefore_seqExec rfl rfl rfl
  · exact h.allocExec_seqExec
  · intro y inst hlatest
    exact h.latestRel y inst hlatest
  · intro r' y hchain hstrong hdefs o henv
    obtain ⟨ei, recv, fresh, hcall⟩ := chainOrigin_call hchain
    have hrx : r' ≠ x := by
      intro hcon
      subst hcon
      rw [hop] at hcall
      cases hcall
    rcases hdefs with hdefs | rfl
    · apply h.chainLatest r' y hchain hstrong hdefs o
      simp only [hrx, if_false] at henv
      exact henv
    · exact absurd rfl hrx
  · exact h.exceptionGhost_seqExec rfl
  · exact h.exceptionGhost2_seqExec rfl

/-- An exact path names one concrete path. -/
theorem PathCorr.eq_of_exactPath {iv : Nat → Nat}
    {path₁ path₂ : List CSel} {path : List Sel}
    (hexact : exactPath path = true)
    (h₁ : PathCorr iv path₁ path) (h₂ : PathCorr iv path₂ path) :
    path₁ = path₂ := by
  induction h₁ generalizing path₂ with
  | nil => cases h₂; rfl
  | fld h₁ ih =>
    cases h₂ with
    | fld h₂ =>
      exact congrArg (List.cons _) (ih (by
        unfold exactPath at hexact ⊢
        simp only [List.all_cons, Bool.and_eq_true] at hexact
        exact hexact.2) h₂)
  | elemConst h₁ ih =>
    cases h₂ with
    | elemConst h₂ =>
      exact congrArg (List.cons _) (ih (by
        unfold exactPath at hexact ⊢
        simp only [List.all_cons, Bool.and_eq_true] at hexact
        exact hexact.2) h₂)
  | elemOnce h₁ ih =>
    cases h₂ with
    | elemOnce h₂ =>
      exact congrArg (List.cons _) (ih (by
        unfold exactPath at hexact ⊢
        simp only [List.all_cons, Bool.and_eq_true] at hexact
        exact hexact.2) h₂)
  | elemMany h₁ ih =>
    unfold exactPath at hexact
    simp at hexact

/-- A strong store's cell is at an exact path. -/
theorem strongStore_exactPath {p : Prog} {a : Nat} {c : ACell}
    (h : strongStore p a = some c) : exactPath c.path = true := by
  unfold strongStore at h
  match hplace : p.place a with
  | none => simp [hplace] at h
  | some ⟨r, path⟩ =>
    simp only [hplace] at h
    split at h
    · cases h
    · rename_i hexact
      have hexact : exactPath path = true := by
        simpa using hexact
      split at h
      · simp at h
        rw [← h.2]
        exact hexact
      · simp at h
        rw [← h]
        exact hexact
      · cases h

/-- A store weak-writes a covered cell, strong update or not: where
the strong update replaces the cell, it replaces it with the stored
tokens. -/
theorem storeTokens_cells_cover {p : Prog} {s : AState} {a : Nat}
    {v : AVal} {c₀ q : ACell} {t : Token}
    (haddr : s.vals a (.addr c₀)) (hcover : cellCover p c₀ q ≠ .none)
    (hv : v t) : (storeTokens p s a v).cells q t := by
  unfold storeTokens
  cases hstrong : strongStore p a with
  | none =>
    simp only [hstrong]
    exact Or.inr (Or.inl ⟨c₀, haddr, hcover, hv⟩)
  | some c =>
    simp only [hstrong]
    by_cases hq : q = c ∧ ∀ t, s.vals a t ↔ t = .addr c
    · rw [if_pos hq]
      exact hv
    · rw [if_neg hq]
      exact Or.inr (Or.inl ⟨c₀, haddr, hcover, hv⟩)

/-- A store keeps a cell's tokens where it does not strongly
replace that cell. -/
theorem storeTokens_cells_old {p : Prog} {s : AState} {a : Nat}
    {v : AVal} {q : ACell} {t : Token}
    (hnot : ¬ (strongStore p a = some q ∧
      ∀ t, s.vals a t ↔ t = .addr q))
    (h : s.cells q t) : (storeTokens p s a v).cells q t := by
  unfold storeTokens
  cases hstrong : strongStore p a with
  | none =>
    simp only [hstrong]
    exact Or.inl h
  | some c =>
    simp only [hstrong]
    by_cases hq : q = c ∧ ∀ t, s.vals a t ↔ t = .addr c
    · obtain ⟨rfl, hq2⟩ := hq
      exact absurd ⟨hstrong, hq2⟩ hnot
    · rw [if_neg hq]
      exact Or.inl h

/-- Storing through an address preserves the invariant: the stored
value's tokens weak-write every covered cell, and a cell the store
strongly replaces is the concrete cell it writes. -/

theorem Inv.step_store {p : Prog} (hwf : p.wf = true)
    (hshape : Shape p) {s : CState} (h : Inv p s)
    {x a v : Nat} {c : CCell}
    (hx : (instrsOf p s.blk)[s.idx]? = some x)
    (hop : p.ops[x]? = some (.store a v))
    (heval : EvalAddr p s a c) (hdefs_v : s.defs v) :
    ∃ h' : Inv p { s with
        idx := s.idx + 1,
        cells := fun c' => if c' = c then some (s.env v)
          else s.cells c' },
      h'.R = h.R ∧ h'.ghost = h.ghost.seqExec (s.blk, s.idx) ∧
      h'.a = abstractStates p (s.blk, s.idx + 1) := by
  have ha_eq : h.a = abstractStates p (s.blk, s.idx) := by
    rcases h.alphaPoint with heq | ⟨hnone, -, -, -, -⟩
    · exact heq
    · rw [hx] at hnone
      cases hnone
  obtain ⟨r, path, hplace⟩ := place_of_store hwf hop
  obtain ⟨known, hr, hdefs_r, henv_r, hcorr⟩ :=
    heval.place_of_place hplace
  have hR : h.R c.1 (rootObj r known) :=
    h.rootRel r known c.1 hr hdefs_r henv_r
  have haddr_tok : h.a.vals a (.addr ⟨rootObj r known, path⟩) := by
    rw [ha_eq]
    unfold rootObj
    exact place_addr_token (closed_abstractStates p (s.blk, s.idx))
      hplace hr
  have htransfer : transfer p (abstractStates p (s.blk, s.idx)) x =
      { storeTokens p (abstractStates p (s.blk, s.idx)) a
          ((abstractStates p (s.blk, s.idx)).vals v) with
        defs := fun y =>
          (abstractStates p (s.blk, s.idx)).defs y ∨ y = x } := by
    unfold transfer
    rw [hop]
  have hcell_next : ∀ q t,
      (storeTokens p h.a a (h.a.vals v)).cells q t →
      (abstractStates p (s.blk, s.idx + 1)).cells q t := by
    intro q t ht
    apply sequential_cells_le_abstractStates hx
    rw [htransfer, ← ha_eq]
    exact ht
  have hcell_cover : ∀ q t,
      cellCover p ⟨rootObj r known, path⟩ q ≠ .none →
      h.a.vals v t →
      (abstractStates p (s.blk, s.idx + 1)).cells q t :=
    fun q t hcover ht =>
      hcell_next q t (storeTokens_cells_cover haddr_tok hcover ht)
  have hcell_old_tok : ∀ q t,
      ¬ (strongStore p a = some q ∧
        ∀ t, h.a.vals a t ↔ t = .addr q) →
      h.a.cells q t →
      (abstractStates p (s.blk, s.idx + 1)).cells q t :=
    fun q t hnot ht =>
      hcell_next q t (storeTokens_cells_old hnot ht)
  have hcell_stored : ∀ q t, h.R c.1 q.obj →
      PathCorr s.iv c.2 q.path → h.a.vals v t →
      (abstractStates p (s.blk, s.idx + 1)).cells q t := by
    intro q t hRq hcorrq ht
    apply hcell_cover q t _ ht
    apply cellCover_of_pathCorr hcorr hcorrq
    exact h.aliasComplete c.1 (rootObj r known) q.obj hR hRq
  have hstrong_cell : ∀ q inst pathc,
      strongStore p a = some q →
      h.R inst q.obj → PathCorr s.iv pathc q.path →
      inst = c.1 ∧ pathc = c.2 := by
    intro q inst pathc hstrong hRq hcorrq
    obtain ⟨r', path', known', hplace', hr', hq⟩ :=
      strongStore_place hstrong
    rw [hplace] at hplace'
    cases hplace'
    have hknown : known' = known := by
      rw [hr] at hr'
      cases hr'
      rfl
    subst hknown
    have hq' : q = ⟨rootObj r known', path⟩ := by
      rw [hq]
      unfold rootObj
      cases known' <;> rfl
    subst hq'
    refine ⟨h.strongStoreUnique a _ hstrong inst c.1 hRq hR, ?_⟩
    exact PathCorr.eq_of_exactPath (strongStore_exactPath hstrong)
      hcorrq hcorr
  have hok_v : operandOK p s.blk v := by
    apply hshape.1 s.blk x (List.mem_of_getElem? hx)
    unfold operandsOf
    rw [hop]
    simp
  refine h.transport_sequential hwf hshape hx rfl rfl rfl rfl ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_

  · exact h.deferShape
  · intro d hd
    exact Or.inl hd
  · intro y hy
    exact hy
  · intro y hy
    exact Or.inl hy
  · intro y hyx _
    rfl
  · refine prov_le_next_of_transfer hx ?_ ha_eq ?_
    · intro ei recv fresh hcall
      rw [hop] at hcall
      cases hcall
    · intro o q hq
      rw [htransfer, ← ha_eq]
      unfold storeTokens
      cases strongStore p a <;> exact hq
  · intro o
    constructor <;> intro hfine <;> exact hfine
  · refine provAll_next_of_transfer hx ?_ ha_eq h.provAll
    intro ei recv fresh hcall
    rw [hop] at hcall
    cases hcall
  · intro m e hm hdefs
    exact h.snapShape m e hm hdefs
  · intro _
    constructor
    · intro b k hcon
      rw [hop] at hcon
      cases hcon
    · intro b ix hcon
      rw [hop] at hcon
      cases hcon
  · intro r' known' inst hr' hdefs henv
    exact h.rootRel r' known' inst hr' hdefs henv
  · intro y hynew hdefs
    rcases hynew with rfl | ⟨param, arg, hlit, rfl⟩
    · obtain ⟨t, ht, ha⟩ := h.alpha.1 y hdefs
      refine ⟨t, ht, sequential_vals_le_abstractStates hx ?_⟩
      rw [htransfer, ← ha_eq]
      unfold storeTokens
      cases strongStore p a <;> exact ha
    · rw [hop] at hlit
      cases hlit
  · intro y hynew
    apply sequential_defs_le_abstractStates hx
    rw [htransfer]
    rcases hynew with rfl | ⟨param, arg, hlit, rfl⟩
    · exact Or.inr rfl
    · rw [hop] at hlit
      cases hlit
  · intro w T hholder hcase
    rcases hcase with ⟨y, hynew, hdefs, hw, hT⟩ |
      ⟨m, e, env, defs, y, known', rfl, hdefs, hm, henv, hdefs',
        hr', hw, hT⟩ |
      ⟨cc, inst, pathc, hT, hRcc, hpath, hcell, hload⟩
    · rcases hynew with rfl | ⟨param, arg, hlit, rfl⟩
      · obtain ⟨tok, ht, ha⟩ := h.alpha.1 y hdefs
        refine Or.inl ⟨h.a.vals y, ?_, ?_, tok, ha, ?_⟩
        · rw [hw]
          exact Holder.env hdefs
            (operandOK_of_mem_instr hshape h.pointValid.1
              (List.mem_of_getElem? hx))
        · intro t ht'
          rw [hT]
          apply sequential_vals_le_abstractStates hx
          rw [htransfer, ← ha_eq]
          unfold storeTokens
          cases strongStore p a <;> exact ht'
        · rw [hw]
          exact ht
      · rw [hop] at hlit
        cases hlit
    · rw [hop] at hm
      cases hm
    · by_cases hcc : (inst, pathc) = c
      · have hw' : w = s.env v := by
          have hcell' := hcell
          simp only [hcc, if_true] at hcell'
          exact Option.some.inj hcell'.symm
        subst hw'
        obtain ⟨tok, ht, ha⟩ := h.alpha.1 v hdefs_v
        refine Or.inl ⟨h.a.vals v, Holder.env hdefs_v hok_v, ?_,
          tok, ha, ht⟩
        intro t ht'
        rw [hT]
        apply hcell_stored cc t _ _ ht'
        · have hinst : inst = c.1 := congrArg Prod.fst hcc
          rw [← hinst]
          exact hRcc
        · have hpathc : pathc = c.2 := congrArg Prod.snd hcc
          rw [← hpathc]
          exact hpath
      · have hcell_old : s.cells (inst, pathc) = some w := by
          have hcell' := hcell
          simp only [hcc, if_false] at hcell'
          exact hcell'
        refine Or.inl ⟨h.a.cells cc,
          Holder.cell hRcc hpath hcell_old hload, ?_, ?_⟩
        · intro t ht
          rw [hT]
          apply hcell_old_tok cc t _ ht
          rintro ⟨hstrong, -⟩
          obtain ⟨hinst, hpathc⟩ :=
            hstrong_cell cc inst pathc hstrong hRcc hpath
          exact hcc (Prod.ext hinst hpathc)
        · exact h.holder_token_exists
            (Holder.cell hRcc hpath hcell_old hload)
  · intro w T hholder hcase
    rcases hcase with ⟨y, hynew, hdefs, hw, hT⟩ |
      ⟨m, e, env, defs, y, known', rfl, hdefs, hm, henv, hdefs',
        hr', hw, hT⟩ |
      ⟨cc, inst, pathc, hT, hRcc, hpath, hcell⟩
    · rcases hynew with rfl | ⟨param, arg, hlit, rfl⟩
      · obtain ⟨tok, ht, ha⟩ := h.alpha.1 y hdefs
        refine Or.inl ⟨h.a.vals y, ?_, ?_, tok, ha, ?_⟩
        · rw [hw]
          exact Holder2.env hdefs
            (operandOK_of_mem_instr hshape h.pointValid.1
              (List.mem_of_getElem? hx))
        · intro t ht'
          rw [hT]
          apply sequential_vals_le_abstractStates hx
          rw [htransfer, ← ha_eq]
          unfold storeTokens
          cases strongStore p a <;> exact ht'
        · rw [hw]
          exact ht
      · rw [hop] at hlit
        cases hlit
    · rw [hop] at hm
      cases hm
    · by_cases hcc : (inst, pathc) = c
      · have hw' : w = s.env v := by
          have hcell' := hcell
          simp only [hcc, if_true] at hcell'
          exact Option.some.inj hcell'.symm
        subst hw'
        obtain ⟨tok, ht, ha⟩ := h.alpha.1 v hdefs_v
        refine Or.inl ⟨h.a.vals v, Holder2.env hdefs_v hok_v, ?_,
          tok, ha, ht⟩
        intro t ht'
        rw [hT]
        apply hcell_stored cc t _ _ ht'
        · have hinst : inst = c.1 := congrArg Prod.fst hcc
          rw [← hinst]
          exact hRcc
        · have hpathc : pathc = c.2 := congrArg Prod.snd hcc
          rw [← hpathc]
          exact hpath
      · have hcell_old : s.cells (inst, pathc) = some w := by
          have hcell' := hcell
          simp only [hcc, if_false] at hcell'
          exact hcell'
        refine Or.inl ⟨h.a.cells cc,
          Holder2.cell hRcc hpath hcell_old, ?_, ?_⟩
        · intro t ht
          rw [hT]
          apply hcell_old_tok cc t _ ht
          rintro ⟨hstrong, -⟩
          obtain ⟨hinst, hpathc⟩ :=
            hstrong_cell cc inst pathc hstrong hRcc hpath
          exact hcc (Prod.ext hinst hpathc)
        · exact h.holder2_token_exists
            (Holder2.cell hRcc hpath hcell_old)
  · intro w T hholder haddrOnly inst pathc hw
    have horigin : ∃ T₀, Holder p h.R s h.a w T₀ ∧
        ∀ t, T₀ t → T t := by
      cases hholder with
      | env hdefs hok =>
        rename_i y
        refine ⟨h.a.vals y, Holder.env hdefs hok, ?_⟩
        intro t ht
        apply sequential_vals_le_abstractStates hx
        rw [htransfer, ← ha_eq]
        unfold storeTokens
        cases strongStore p a <;> exact ht
      | cell hRcc hpath hcell hload =>
        rename_i cc inst₀ path₀
        by_cases hcc : (inst₀, path₀) = c
        · have hw' : w = s.env v := by
            have hcell' := hcell
            simp only [hcc, if_true] at hcell'
            exact Option.some.inj hcell'.symm
          subst hw'
          refine ⟨h.a.vals v, Holder.env hdefs_v hok_v, ?_⟩
          intro t ht
          apply hcell_stored cc t _ _ ht
          · have hinst : inst₀ = c.1 := congrArg Prod.fst hcc
            rw [← hinst]
            exact hRcc
          · have hpathc : path₀ = c.2 := congrArg Prod.snd hcc
            rw [← hpathc]
            exact hpath
        · have hcell_old : s.cells (inst₀, path₀) = some w := by
            have hcell' := hcell
            simp only [hcc, if_false] at hcell'
            exact hcell'
          refine ⟨h.a.cells cc,
            Holder.cell hRcc hpath hcell_old hload, ?_⟩
          intro t ht
          apply hcell_old_tok cc t _ ht
          rintro ⟨hstrong, -⟩
          obtain ⟨hinst, hpathc⟩ :=
            hstrong_cell cc inst₀ path₀ hstrong hRcc hpath
          exact hcc (Prod.ext hinst hpathc)
      | frame hf hdefs hok =>
        rename_i f y
        exact ⟨_, Holder.frame hf hdefs hok, fun t ht => ht⟩
      | defer hd hdefs hr' =>
        rename_i d y known'
        exact ⟨_, Holder.defer hd hdefs hr', fun t ht => ht⟩
      | snap hdefs hm henv hdefs' hr' =>
        rename_i m e y env defs known'
        exact ⟨_, Holder.snap hdefs hm henv hdefs' hr',
          fun t ht => ht⟩
    obtain ⟨T₀, hholder₀, hsub⟩ := horigin
    have haddr₀ : AddressOnly T₀ :=
      fun t ht => haddrOnly t (hsub t ht)
    obtain ⟨o, path', htok, hval, hread⟩ :=
      h.alpha.2.2.2.1 w T₀ hholder₀ haddr₀ inst pathc hw
    refine ⟨o, path', hsub _ htok, hval, ?_, ?_⟩
    · intro w' hcell'
      by_cases hcc : (inst, pathc) = c
      · have hw' : w' = s.env v := by
          simp only [hcc, if_true] at hcell'
          exact Option.some.inj hcell'.symm
        subst hw'
        obtain ⟨t, ht, ha⟩ := h.alpha.1 v hdefs_v
        refine ⟨t, ht, hcell_stored ⟨o, path'⟩ t ?_ ?_ ha⟩
        · have hinst : inst = c.1 := congrArg Prod.fst hcc
          rw [← hinst]
          unfold ValToken at hval
          rw [hw] at hval
          exact hval.1
        · have hpathc : pathc = c.2 := congrArg Prod.snd hcc
          rw [← hpathc]
          unfold ValToken at hval
          rw [hw] at hval
          exact hval.2
      · have hcell_old : s.cells (inst, pathc) = some w' := by
          simp only [hcc, if_false] at hcell'
          exact hcell'
        obtain ⟨t, ht, ha⟩ := hread.1 w' hcell_old
        refine ⟨t, ht, hcell_old_tok ⟨o, path'⟩ t ?_ ha⟩
        rintro ⟨hstrong, -⟩
        have hval' := hval
        unfold ValToken at hval'
        rw [hw] at hval'
        obtain ⟨hinst, hpathc⟩ :=
          hstrong_cell ⟨o, path'⟩ inst pathc hstrong hval'.1 hval'.2
        exact hcc (Prod.ext hinst hpathc)
    · intro hcell'
      by_cases hcc : (inst, pathc) = c
      · simp only [hcc, if_true] at hcell'
        cases hcell'
      · have hcell_old : s.cells (inst, pathc) = none := by
          simp only [hcc, if_false] at hcell'
          exact hcell'
        rcases hread.2 hcell_old with ha | ha
        · refine Or.inl (hcell_old_tok ⟨o, path'⟩ .nil ?_ ha)
          rintro ⟨hstrong, -⟩
          have hval' := hval
          unfold ValToken at hval'
          rw [hw] at hval'
          obtain ⟨hinst, hpathc⟩ :=
            hstrong_cell ⟨o, path'⟩ inst pathc hstrong hval'.1
              hval'.2
          exact hcc (Prod.ext hinst hpathc)
        · refine Or.inr (hcell_old_tok ⟨o, path'⟩ .unknown ?_ ha)
          rintro ⟨hstrong, -⟩
          have hval' := hval
          unfold ValToken at hval'
          rw [hw] at hval'
          obtain ⟨hinst, hpathc⟩ :=
            hstrong_cell ⟨o, path'⟩ inst pathc hstrong hval'.1
              hval'.2
          exact hcc (Prod.ext hinst hpathc)
  · intro r' known' inst hr' hdefs henv hRr pathc path' hcorr'
    have hread := h.alpha.2.2.2.2.1 r' known' inst hr' hdefs henv hRr
      pathc path' hcorr'
    refine ⟨?_, ?_⟩
    · intro w' hcell'
      by_cases hcc : (inst, pathc) = c
      · have hw' : w' = s.env v := by
          simp only [hcc, if_true] at hcell'
          exact Option.some.inj hcell'.symm
        subst hw'
        obtain ⟨t, ht, ha⟩ := h.alpha.1 v hdefs_v
        refine ⟨t, ht,
          hcell_stored ⟨rootObj r' known', path'⟩ t ?_ ?_ ha⟩
        · have hinst : inst = c.1 := congrArg Prod.fst hcc
          rw [← hinst]
          exact hRr
        · have hpathc : pathc = c.2 := congrArg Prod.snd hcc
          rw [← hpathc]
          exact hcorr'
      · have hcell_old : s.cells (inst, pathc) = some w' := by
          simp only [hcc, if_false] at hcell'
          exact hcell'
        obtain ⟨t, ht, ha⟩ := hread.1 w' hcell_old
        refine ⟨t, ht,
          hcell_old_tok ⟨rootObj r' known', path'⟩ t ?_ ha⟩
        rintro ⟨hstrong, -⟩
        obtain ⟨hinst, hpathc⟩ :=
          hstrong_cell ⟨rootObj r' known', path'⟩ inst pathc
            hstrong hRr hcorr'
        exact hcc (Prod.ext hinst hpathc)
    · intro hcell'
      by_cases hcc : (inst, pathc) = c
      · simp only [hcc, if_true] at hcell'
        cases hcell'
      · have hcell_old : s.cells (inst, pathc) = none := by
          simp only [hcc, if_false] at hcell'
          exact hcell'
        rcases hread.2 hcell_old with ha | ha
        · refine Or.inl
            (hcell_old_tok ⟨rootObj r' known', path'⟩ .nil ?_ ha)
          rintro ⟨hstrong, -⟩
          obtain ⟨hinst, hpathc⟩ :=
            hstrong_cell ⟨rootObj r' known', path'⟩ inst pathc
              hstrong hRr hcorr'
          exact hcc (Prod.ext hinst hpathc)
        · refine Or.inr
            (hcell_old_tok ⟨rootObj r' known', path'⟩ .unknown ?_ ha)
          rintro ⟨hstrong, -⟩
          obtain ⟨hinst, hpathc⟩ :=
            hstrong_cell ⟨rootObj r' known', path'⟩ inst pathc
              hstrong hRr hcorr'
          exact hcc (Prod.ext hinst hpathc)
  · intro inst pathc o path' hR hpath w T path₀ hholder hw
    have horigin : ∃ T₀, Holder2 p h.R s h.a w T₀ ∧
        ∀ t, T₀ t → T t := by
      cases hholder with
      | env hdefs hok =>
        rename_i y
        refine ⟨h.a.vals y, Holder2.env hdefs hok, ?_⟩
        intro t ht
        apply sequential_vals_le_abstractStates hx
        rw [htransfer, ← ha_eq]
        unfold storeTokens
        cases strongStore p a <;> exact ht
      | cell hRcc hpathcc hcell =>
        rename_i cc inst₀ path₁
        by_cases hcc : (inst₀, path₁) = c
        · have hw' : w = s.env v := by
            have hcell' := hcell
            simp only [hcc, if_true] at hcell'
            exact Option.some.inj hcell'.symm
          subst hw'
          refine ⟨h.a.vals v, Holder2.env hdefs_v hok_v, ?_⟩
          intro t ht
          apply hcell_stored cc t _ _ ht
          · have hinst : inst₀ = c.1 := congrArg Prod.fst hcc
            rw [← hinst]
            exact hRcc
          · have hpathc : path₁ = c.2 := congrArg Prod.snd hcc
            rw [← hpathc]
            exact hpathcc
        · have hcell_old : s.cells (inst₀, path₁) = some w := by
            have hcell' := hcell
            simp only [hcc, if_false] at hcell'
            exact hcell'
          refine ⟨h.a.cells cc,
            Holder2.cell hRcc hpathcc hcell_old, ?_⟩
          intro t ht
          apply hcell_old_tok cc t _ ht
          rintro ⟨hstrong, -⟩
          obtain ⟨hinst, hpathc⟩ :=
            hstrong_cell cc inst₀ path₁ hstrong hRcc hpathcc
          exact hcc (Prod.ext hinst hpathc)
      | frame hf hdefs hok =>
        rename_i f y
        exact ⟨_, Holder2.frame hf hdefs hok, fun t ht => ht⟩
      | defer hd hdefs hr' =>
        rename_i d y known'
        exact ⟨_, Holder2.defer hd hdefs hr', fun t ht => ht⟩
      | snap hdefs hm henv hdefs' hr' =>
        rename_i m e y env defs known'
        exact ⟨_, Holder2.snap hdefs hm henv hdefs' hr',
          fun t ht => ht⟩
    obtain ⟨T₀, hholder₀, hsub⟩ := horigin
    rcases h.alpha.2.2.2.2.2 inst pathc o path' hR hpath w T₀ path₀
        hholder₀ hw with
      ⟨o', path'', htok, hR', hsome, hnone⟩ |
      ⟨hunknown, hsome, hnone⟩
    · refine Or.inl ⟨o', path'', hsub _ htok, hR', ?_, ?_⟩
      · intro w' hcell'
        by_cases hcc : (inst, pathc) = c
        · have hw' : w' = s.env v := by
            simp only [hcc, if_true] at hcell'
            exact Option.some.inj hcell'.symm
          subst hw'
          obtain ⟨t, ht, ha⟩ := h.alpha.1 v hdefs_v
          refine ⟨t, ht, hcell_stored ⟨o, path'⟩ t ?_ ?_ ha⟩
          · have hinst : inst = c.1 := congrArg Prod.fst hcc
            rw [← hinst]
            exact hR
          · have hpathc : pathc = c.2 := congrArg Prod.snd hcc
            rw [← hpathc]
            exact hpath
        · have hcell_old : s.cells (inst, pathc) = some w' := by
            simp only [hcc, if_false] at hcell'
            exact hcell'
          obtain ⟨t, ht, ha⟩ := hsome w' hcell_old
          refine ⟨t, ht, hcell_old_tok ⟨o, path'⟩ t ?_ ha⟩
          rintro ⟨hstrong, -⟩
          obtain ⟨hinst, hpathc⟩ :=
            hstrong_cell ⟨o, path'⟩ inst pathc hstrong hR hpath
          exact hcc (Prod.ext hinst hpathc)
      · intro hcell'
        by_cases hcc : (inst, pathc) = c
        · simp only [hcc, if_true] at hcell'
          cases hcell'
        · have hcell_old : s.cells (inst, pathc) = none := by
            simp only [hcc, if_false] at hcell'
            exact hcell'
          rcases hnone hcell_old with ha | ha
          · refine Or.inl (hcell_old_tok ⟨o, path'⟩ .nil ?_ ha)
            rintro ⟨hstrong, -⟩
            obtain ⟨hinst, hpathc⟩ :=
              hstrong_cell ⟨o, path'⟩ inst pathc hstrong hR hpath
            exact hcc (Prod.ext hinst hpathc)
          · refine Or.inr
              (hcell_old_tok ⟨o, path'⟩ .unknown ?_ ha)
            rintro ⟨hstrong, -⟩
            obtain ⟨hinst, hpathc⟩ :=
              hstrong_cell ⟨o, path'⟩ inst pathc hstrong hR hpath
            exact hcc (Prod.ext hinst hpathc)
    · refine Or.inr ⟨hsub _ hunknown, ?_, ?_⟩
      · intro w' hcell'
        by_cases hcc : (inst, pathc) = c
        · have hw' : w' = s.env v := by
            simp only [hcc, if_true] at hcell'
            exact Option.some.inj hcell'.symm
          subst hw'
          obtain ⟨t, ht, ha⟩ := h.alpha.1 v hdefs_v
          refine ⟨t, ht, Or.inl (hcell_stored ⟨o, path'⟩ t ?_ ?_
            ha)⟩
          · have hinst : inst = c.1 := congrArg Prod.fst hcc
            rw [← hinst]
            exact hR
          · have hpathc : pathc = c.2 := congrArg Prod.snd hcc
            rw [← hpathc]
            exact hpath
        · have hcell_old : s.cells (inst, pathc) = some w' := by
            simp only [hcc, if_false] at hcell'
            exact hcell'
          obtain ⟨t, ht, ha⟩ := hsome w' hcell_old
          refine ⟨t, ht, ?_⟩
          rcases ha with ha | rfl
          · refine Or.inl (hcell_old_tok ⟨o, path'⟩ t ?_ ha)
            rintro ⟨hstrong, -⟩
            obtain ⟨hinst, hpathc⟩ :=
              hstrong_cell ⟨o, path'⟩ inst pathc hstrong hR hpath
            exact hcc (Prod.ext hinst hpathc)
          · exact Or.inr rfl
      · intro hcell'
        exact Or.inr (Or.inr True.intro)
  · intro inst pathc o path' hR hpath
    by_cases hcc : (inst, pathc) = c
    · refine ⟨fun w hw => ?_, fun hw => ?_⟩
      · have hw' : w = s.env v := by
          simp only [hcc, if_true] at hw
          exact Option.some.inj hw.symm
        subst hw'
        obtain ⟨t, ht, ha⟩ := h.alpha.1 v hdefs_v
        refine ⟨t, ht, hcell_stored ⟨o, path'⟩ t ?_ ?_ ha⟩
        · have hinst : inst = c.1 := congrArg Prod.fst hcc
          rw [← hinst]
          exact hR
        · have hpathc : pathc = c.2 := congrArg Prod.snd hcc
          rw [← hpathc]
          exact hpath
      · simp only [hcc, if_true] at hw
        cases hw
    · obtain ⟨hsome, hnone⟩ := h.alphaCellsToken inst pathc o path'
        hR hpath
      refine ⟨fun w hw => ?_, fun hw => ?_⟩
      · have hw' : s.cells (inst, pathc) = some w := by
          simp only [hcc, if_false] at hw
          exact hw
        obtain ⟨t, ht, ha⟩ := hsome w hw'
        refine ⟨t, ht, hcell_old_tok ⟨o, path'⟩ t ?_ ha⟩
        rintro ⟨hstrong, -⟩
        obtain ⟨hinst, hpathc⟩ :=
          hstrong_cell ⟨o, path'⟩ inst pathc hstrong hR hpath
        exact hcc (Prod.ext hinst hpathc)
      · have hw' : s.cells (inst, pathc) = none := by
          simp only [hcc, if_false] at hw
          exact hw
        rcases hnone hw' with ha | ha
        · refine Or.inl (hcell_old_tok ⟨o, path'⟩ .nil ?_ ha)
          rintro ⟨hstrong, -⟩
          obtain ⟨hinst, hpathc⟩ :=
            hstrong_cell ⟨o, path'⟩ inst pathc hstrong hR hpath
          exact hcc (Prod.ext hinst hpathc)
        · refine Or.inr (hcell_old_tok ⟨o, path'⟩ .unknown ?_ ha)
          rintro ⟨hstrong, -⟩
          obtain ⟨hinst, hpathc⟩ :=
            hstrong_cell ⟨o, path'⟩ inst pathc hstrong hR hpath
          exact hcc (Prod.ext hinst hpathc)
  · exact h.execBefore_seqExec rfl rfl rfl
  · exact h.allocExec_seqExec
  · intro y inst hlatest
    exact h.latestRel y inst hlatest
  · intro r' y hchain hstrong hdefs o henv
    exact h.chainLatest r' y hchain hstrong hdefs o henv
  · exact h.exceptionGhost_seqExec rfl
  · exact h.exceptionGhost2_seqExec rfl

/-- A token reading is monotone in the relation. -/
theorem ValToken.mono {p : Prog} {R R' : Nat → AObj → Prop}
    {iv : Nat → Nat} {w : CVal} {t : Token}
    (hmono : ∀ o a, R o a → R' o a)
    (h : ValToken p R iv w t) : ValToken p R' iv w t := by
  cases w with
  | nil => cases t <;> exact h
  | obj o =>
    cases t with
    | obj aobj => exact hmono o aobj h
    | _ => exact h
  | addr inst path =>
    cases t with
    | addr c => exact ⟨hmono inst c.obj h.1, h.2⟩
    | _ => exact h
  | ctx fresh => cases t <;> exact h
  | closure e env defs =>
    cases t with
    | obj aobj =>
      cases aobj with
      | site x => exact h
      | unknown origin ty => exact h
    | _ => exact h

/-- Transport to a state whose relation and heap may have grown:
the old holders' silent tokens are discharged by the caller,
who knows what the step wrote. -/
theorem Inv.transport_R {p : Prog} {s s' : CState} (h : Inv p s)
    {R' : Nat → AObj → Prop} {ghost' : Ghost} {a' : AState}
    (hle : ∀ o q, h.a.prov o q → a'.prov o q)
    (haliasComplete : ∀ o a a', R' o a → R' o a' →
      a = a' ∨ mayAlias p a a' = true)
    (hunknownUnique : ∀ o o' origin ty, R' o (.unknown origin ty) →
      R' o' (.unknown origin ty) → o = o')
    (hunknownOrigin : ∀ o origin ty, R' o (.unknown origin ty) →
      ty = .other 0 ∧ p.ops[origin]? = some (.root false))
    (hsiteOrigin : ∀ o x, R' o (.site x) →
      (∃ ei recv fresh, p.ops[x]? = some (.call ei recv fresh)) ∨
      p.ops[x]? = some (.root true))
    (hstrongStoreUnique : ∀ addrId c, strongStore p addrId = some c →
      ∀ inst inst', R' inst c.obj → R' inst' c.obj → inst = inst')
    (hholderFine_old : ∀ w T T' except o bobj,
      Holder p R' s' a' w T' →
      Holder p h.R s h.a w T → (∀ t, T t → T' t) →
      (∃ tok, T tok ∧ ValToken p h.R s.iv w tok) →
      SilentExcept a' T' except → w = .obj o → T' (.obj bobj) →
      ValToken p R' s'.iv w (.obj bobj) →
      LoggedFineObj s' o ∨
        ((bobj = except ∨ mayAlias p bobj except = true) ∧
          ¬ TokenSilent a' (.obj except) ∧
          R' o except))
    (hexception_old : ∀ w T T' except o,
      Holder p R' s' a' w T' →
      Holder p h.R s h.a w T → (∀ t, T t → T' t) →
      (∃ tok, T tok ∧ ValToken p h.R s.iv w tok) →
      SilentExcept a' T' except → ¬ TokenSilent a' (.obj except) →
      w = .obj o →
      ValToken p R' s'.iv w (.obj except) → StrongAObj p except →
      LoggedFineObj s' o ∨
      (∃ x, except = .site x ∧ ghost'.latest x = some o ∧
        ∀ e, (∃ b ∈ bodyBlocks p e, x ∈ instrsOf p b) →
          ghost'.instEpoch o = ghost'.allocEpoch x ∧
          ghost'.allocEpoch x ≤ ghost'.epoch e ∧
          HolderPlace p R' s' w) ∨
      (∃ origin ty, except = .unknown origin ty) ∨
    a'.prov except .unknown)
    (hholderFine2_old : ∀ w T T' except o bobj,
      Holder2 p R' s' a' w T' → Holder2 p h.R s h.a w T →
      (∀ t, T t → T' t) →
      (∃ tok, T tok ∧ ValToken p h.R s.iv w tok) →
      SilentExcept a' T' except → w = .obj o → T' (.obj bobj) →
      ValToken p R' s'.iv w (.obj bobj) →
      LoggedFineObj s' o ∨
        ((bobj = except ∨ mayAlias p bobj except = true) ∧
          ¬ TokenSilent a' (.obj except) ∧ R' o except))
    (hexception2_old : ∀ w T T' except o,
      Holder2 p R' s' a' w T' → Holder2 p h.R s h.a w T →
      (∀ t, T t → T' t) →
      (∃ tok, T tok ∧ ValToken p h.R s.iv w tok) →
      SilentExcept a' T' except → ¬ TokenSilent a' (.obj except) →
      w = .obj o → ValToken p R' s'.iv w (.obj except) →
      StrongAObj p except →
      LoggedFineObj s' o ∨
      (∃ x, except = .site x ∧ ghost'.latest x = some o ∧
        ∀ e, (∃ b ∈ bodyBlocks p e, x ∈ instrsOf p b) →
          ghost'.instEpoch o = ghost'.allocEpoch x ∧
          ghost'.allocEpoch x ≤ ghost'.epoch e ∧
          HolderPlace p R' s' w) ∨
      (∃ origin ty, except = .unknown origin ty) ∨
      a'.prov except .unknown)
    (hiv : s'.iv = s.iv)
    (halphaPoint : a' = abstractStates p (s'.blk, s'.idx) ∨
      ((instrsOf p s'.blk)[s'.idx]? = none ∧ p.succsOf s'.blk = [] ∧
        s'.frames = [] ∧ s'.defers ≠ [] ∧
        a' = (abstractStates p (s'.blk, s'.idx)).join
          (exitsJoin p (abstractStates p)
            ((closureEntries p).flatMap (bodyBlocks p)))))
    (ha_le : a'.le (abstractStates p (s'.blk, s'.idx)) ∨
      ((instrsOf p s'.blk)[s'.idx]? = none ∧ p.succsOf s'.blk = [] ∧
        s'.frames = [] ∧ s'.defers ≠ [] ∧
        a'.le ((abstractStates p (s'.blk, s'.idx)).join
          (exitsJoin p (abstractStates p)
            ((closureEntries p).flatMap (bodyBlocks p))))))
    (hclosed : Closed p a')
    (hpointValid : s'.blk < p.blocks.length ∧
      s'.idx ≤ (instrsOf p s'.blk).length)
    (hrootRel : ∀ r known inst, p.ops[r]? = some (.root known) →
      s'.defs r → s'.env r = .addr inst [] → R' inst (rootObj r known))
    (hdefsOperandOK : ∀ v, s'.defs v → operandOK p s'.blk v)
    (hdefsShape : ∀ v, s'.defs v →
      (∀ b k, p.ops[v]? ≠ some (.fieldAddr b k)) ∧
      (∀ b ix, p.ops[v]? ≠ some (.indexAddr b ix)))
    (hdefsOrigin : ∀ v, s'.defs v → DefsOrigin p s'.blk v)
    (hsnapShape : ∀ m e, p.ops[m]? = some (Op.mkClosure e) → s'.defs m →
      ∃ env defs, s'.env m = .closure e env defs ∧
        ∀ v, defs v → capturedBy p e v = true ∧ s'.defs v ∧
          ∃ known inst, p.ops[v]? = some (.root known) ∧
            env v = .addr inst [] ∧ R' inst (rootObj v known))
    (hdeferShape : ∀ d ∈ s'.defers, ∃ m : Nat,
      p.ops[m]? = some (Op.mkClosure d.1) ∧
      (∃ b i x : Nat, (instrsOf p b)[i]? = some x ∧
        p.ops[x]? = some (Op.deferFn d.1)) ∧
      ∀ v, d.2.2 v → capturedBy p d.1 v = true ∧
        ∃ known inst, p.ops[v]? = some (.root known) ∧
          d.2.1 v = .addr inst [] ∧ R' inst (rootObj v known))
    (hframeVals : ∀ f ∈ s'.frames,
      f.blk < p.blocks.length ∧ f.idx ≤ (instrsOf p f.blk).length ∧
      (∀ o, ∃ q, (abstractStates p (f.blk, f.idx)).prov o q) ∧
      (∀ v, f.defs v →
        (∃ t, ValToken p R' s'.iv (f.env v) t ∧
          (abstractStates p (f.blk, f.idx)).vals v t) ∧
        (abstractStates p (f.blk, f.idx)).defs v ∧
        operandOK p f.blk v ∧
        (∀ b k, p.ops[v]? ≠ some (.fieldAddr b k)) ∧
        (∀ b ix, p.ops[v]? ≠ some (.indexAddr b ix))) ∧
      (∀ m e, p.ops[m]? = some (Op.mkClosure e) → f.defs m →
        ∃ env defs, f.env m = .closure e env defs ∧
          ∀ v, defs v → capturedBy p e v = true ∧ f.defs v ∧
            ∃ known inst, p.ops[v]? = some (.root known) ∧
              env v = .addr inst [] ∧ R' inst (rootObj v known)) ∧
      (∀ v, f.defs v → DefsOrigin p f.blk v))
    (hframePersist : ∀ f ∈ s'.frames, ∀ v, f.defs v →
      a'.defs v ∧ ∀ t, (abstractStates p (f.blk, f.idx)).vals v t →
        a'.vals v t)
    (hframeOriginValid : ∀ f ∈ s'.frames, FrameOriginValid p f)
    (htopBody : ∀ f rest, s'.frames = f :: rest →
      s'.blk ∈ bodyBlocks p f.origin.entry)
    (hstackBody : ∀ f g rest, s'.frames = f :: g :: rest →
      f.blk ∈ bodyBlocks p g.origin.entry)
    (hexecBefore : ∀ pt, ghost'.exec pt → Before p pt s')
    (hallocExec : ∀ x inst, R' inst (.site x) →
      ∃ pt, ghost'.exec pt ∧ (instrsOf p pt.1)[pt.2]? = some x)
    (hlatestRel : ∀ x inst, ghost'.latest x = some inst →
      R' inst (.site x))
    (hchainLatest : ∀ r x, chainOrigin p p.ops.length r = some x →
      strongObject p x = true →
      s'.defs r → ∀ o, s'.env r = .obj o → ghost'.latest x = some o)
    (hprovAll : ∀ o, ∃ q, a'.prov o q)
    (hfuncRegion : s'.frames = [] → p.cloOf s'.blk = false)
    (hframeRegion : ∀ f, s'.frames = [f] → p.cloOf f.blk = false)
    (hrootHolderDefs : ∀ r known, p.ops[r]? = some (.root known) →
      (∃ inst, (s'.defs r ∧ s'.env r = .addr inst []) ∨
        (∃ f ∈ s'.frames, f.defs r ∧ f.env r = .addr inst []) ∨
        (∃ d ∈ s'.defers, d.2.2 r ∧ d.2.1 r = .addr inst []) ∨
        (∃ m e env defs, s'.defs m ∧
          p.ops[m]? = some (Op.mkClosure e) ∧
          s'.env m = .closure e env defs ∧ defs r ∧
          env r = .addr inst [])) →
      a'.defs r)
    (horigin : ∀ w T', Holder p R' s' a' w T' →
      ((∃ T, Holder p h.R s h.a w T ∧ (∀ t, T t → T' t) ∧
        (∃ tok, T tok ∧ ValToken p h.R s.iv w tok)) ∨
        HolderDirect p R' s' a' ghost' w T') ∧
        (∀ a₁ : AState,
          (SilentCapable a₁ T' ∨ (∃ except, SilentExcept a₁ T' except) ∨
            AddressOnly T') →
          ∀ t, T' t → HolderReachTok p a' T' t) ∧
        (∀ a₁ : AState,
          (SilentCapable a₁ T' ∨ (∃ except, SilentExcept a₁ T' except) ∨
            AddressOnly T') →
          ∀ o, T' (.obj o) → ∃ q, a'.prov o q) ∧
        (∀ o bobj, T' (.obj bobj) → w = .obj o →
          ValToken p R' s'.iv w (.obj bobj) → ∃ q, a'.prov bobj q))
    (halphaVals : ∀ v, s'.defs v →
      ∃ t, ValToken p R' s'.iv (s'.env v) t ∧ a'.vals v t)
    (halphaDefs : ∀ v, s'.defs v → a'.defs v)
    (halphaAddress : ∀ w T, Holder p R' s' a' w T → AddressOnly T →
      ∀ inst path, w = .addr inst path →
      ∃ o path', T (.addr ⟨o, path'⟩) ∧
        ValToken p R' s'.iv w (.addr ⟨o, path'⟩) ∧
        (∀ v, s'.cells (inst, path) = some v →
          ∃ t, ValToken p R' s'.iv v t ∧ a'.cells ⟨o, path'⟩ t) ∧
        (s'.cells (inst, path) = none →
          a'.cells ⟨o, path'⟩ .nil ∨ a'.cells ⟨o, path'⟩ .unknown))
    (halphaRoot : ∀ r known inst, p.ops[r]? = some (.root known) →
      s'.defs r → s'.env r = .addr inst [] → R' inst (rootObj r known) →
      ∀ path path', PathCorr s'.iv path path' →
      (∀ v, s'.cells (inst, path) = some v →
        ∃ t, ValToken p R' s'.iv v t ∧
          a'.cells ⟨rootObj r known, path'⟩ t) ∧
      (s'.cells (inst, path) = none →
        a'.cells ⟨rootObj r known, path'⟩ .nil ∨
          a'.cells ⟨rootObj r known, path'⟩ .unknown))
    (halphaCells : ∀ inst path o path', R' inst o →
      PathCorr s'.iv path path' →
      ∀ w T path₀, Holder2 p R' s' a' w T → w = .addr inst path₀ →
      (∃ o' path'', T (.addr ⟨o', path''⟩) ∧ R' inst o' ∧
        (∀ v, s'.cells (inst, path) = some v →
          ∃ t, ValToken p R' s'.iv v t ∧ a'.cells ⟨o, path'⟩ t) ∧
        (s'.cells (inst, path) = none →
          a'.cells ⟨o, path'⟩ .nil ∨ a'.cells ⟨o, path'⟩ .unknown)) ∨
      (T .unknown ∧
        (∀ v, s'.cells (inst, path) = some v →
          ∃ t, ValToken p R' s'.iv v t ∧
            (a'.cells ⟨o, path'⟩ t ∨ t = .unknown)) ∧
        (s'.cells (inst, path) = none →
          a'.cells ⟨o, path'⟩ .nil ∨ a'.cells ⟨o, path'⟩ .unknown ∨
            True)))
    (hprovPoint : ∀ w T, Holder p R' s' a' w T → ∀ a₁ : AState,
      (SilentCapable a₁ T ∨ (∃ except, SilentExcept a₁ T except) ∨
        AddressOnly T) →
      (∀ v, operandOK p s'.blk v → s'.defs v → w = s'.env v →
        ∀ o, (abstractStates p (s'.blk, s'.idx)).vals v (.obj o) →
          ∃ q, (abstractStates p (s'.blk, s'.idx)).prov o q) ∧
      (∀ c inst path, LoadableCell p R' s' inst c → R' inst c.obj →
        PathCorr s'.iv path c.path → s'.cells (inst, path) = some w →
        ∀ o, (abstractStates p (s'.blk, s'.idx)).cells c (.obj o) →
          ∃ q, (abstractStates p (s'.blk, s'.idx)).prov o q))
    (hholderFineCurrent :
      ((instrsOf p s'.blk)[s'.idx]? = none ∧ p.succsOf s'.blk = [] ∧
        s'.frames = [] ∧ s'.defers ≠ [] ∧
        a' = (abstractStates p (s'.blk, s'.idx)).join
          (exitsJoin p (abstractStates p)
            ((closureEntries p).flatMap (bodyBlocks p)))) →
      ∀ v, s'.defs v → operandOK p s'.blk v → ∀ except,
        SilentExcept a' ((abstractStates p (s'.blk, s'.idx)).vals v)
          except →
        ∀ o bobj, s'.env v = .obj o →
        (abstractStates p (s'.blk, s'.idx)).vals v (.obj bobj) →
        ValToken p R' s'.iv (s'.env v) (.obj bobj) →
        LoggedFineObj s' o ∨
          ((bobj = except ∨ mayAlias p bobj except = true) ∧
            ¬ TokenSilent a' (.obj except) ∧ R' o except))
    (hexceptionLatestCurrent :
      ((instrsOf p s'.blk)[s'.idx]? = none ∧ p.succsOf s'.blk = [] ∧
        s'.frames = [] ∧ s'.defers ≠ [] ∧
        a' = (abstractStates p (s'.blk, s'.idx)).join
          (exitsJoin p (abstractStates p)
            ((closureEntries p).flatMap (bodyBlocks p)))) →
      ∀ v, s'.defs v → operandOK p s'.blk v → ∀ except,
        SilentExcept a' ((abstractStates p (s'.blk, s'.idx)).vals v)
          except →
        ¬ TokenSilent a' (.obj except) →
        ∀ o, s'.env v = .obj o →
        ValToken p R' s'.iv (s'.env v) (.obj except) →
        StrongAObj p except →
        LoggedFineObj s' o ∨
        (∃ x, except = .site x ∧ ghost'.latest x = some o ∧
          ∀ e, (∃ b ∈ bodyBlocks p e, x ∈ instrsOf p b) →
            ghost'.instEpoch o = ghost'.allocEpoch x ∧
            ghost'.allocEpoch x ≤ ghost'.epoch e ∧
            HolderPlace p R' s' (s'.env v)) ∨
        (∃ origin ty, except = .unknown origin ty) ∨
        a'.prov except .unknown)
    (hvalsCurrentToken :
      ((instrsOf p s'.blk)[s'.idx]? = none ∧ p.succsOf s'.blk = [] ∧
        s'.frames = [] ∧ s'.defers ≠ [] ∧
        a' = (abstractStates p (s'.blk, s'.idx)).join
          (exitsJoin p (abstractStates p)
            ((closureEntries p).flatMap (bodyBlocks p)))) →
      (∀ v, s'.defs v →
        (∃ t, ValToken p R' s'.iv (s'.env v) t ∧
          (abstractStates p (s'.blk, s'.idx)).vals v t) ∧
        (abstractStates p (s'.blk, s'.idx)).defs v) ∧
      ∀ o, ∃ q, (abstractStates p (s'.blk, s'.idx)).prov o q)
    (horigin2 : ∀ w T', Holder2 p R' s' a' w T' →
      (∃ T, Holder2 p h.R s h.a w T ∧ (∀ t, T t → T' t) ∧
        (∃ tok, T tok ∧ ValToken p h.R s.iv w tok)) ∨
        HolderDirect p R' s' a' ghost' w T')
    (halphaCellsToken : ∀ inst path o path', R' inst o →
      PathCorr s'.iv path path' →
      (∀ w, s'.cells (inst, path) = some w →
        ∃ t, ValToken p R' s'.iv w t ∧ a'.cells ⟨o, path'⟩ t) ∧
      (s'.cells (inst, path) = none →
        a'.cells ⟨o, path'⟩ .nil ∨ a'.cells ⟨o, path'⟩ .unknown))
    (hexceptionGhost : ∀ w T' except o,
      Holder p R' s' a' w T' → SilentExcept a' T' except →
      ¬ TokenSilent a' (.obj except) →
      w = .obj o → ValToken p R' s'.iv w (.obj except) →
      StrongAObj p except →
      (∃ x, except = .site x ∧ h.ghost.latest x = some o ∧
        ∀ e, (∃ b ∈ bodyBlocks p e, x ∈ instrsOf p b) →
          h.ghost.instEpoch o = h.ghost.allocEpoch x ∧
          h.ghost.allocEpoch x ≤ h.ghost.epoch e ∧
          HolderPlace p h.R s w) →
      LoggedFineObj s' o ∨
      (∃ x, except = .site x ∧ ghost'.latest x = some o ∧
        ∀ e, (∃ b ∈ bodyBlocks p e, x ∈ instrsOf p b) →
          ghost'.instEpoch o = ghost'.allocEpoch x ∧
          ghost'.allocEpoch x ≤ ghost'.epoch e ∧
          HolderPlace p R' s' w))
    (hexceptionGhost2 : ∀ w T' except o,
      Holder2 p R' s' a' w T' → SilentExcept a' T' except →
      ¬ TokenSilent a' (.obj except) →
      w = .obj o → ValToken p R' s'.iv w (.obj except) →
      StrongAObj p except →
      (∃ x, except = .site x ∧ h.ghost.latest x = some o ∧
        ∀ e, (∃ b ∈ bodyBlocks p e, x ∈ instrsOf p b) →
          h.ghost.instEpoch o = h.ghost.allocEpoch x ∧
          h.ghost.allocEpoch x ≤ h.ghost.epoch e ∧
          HolderPlace p h.R s w) →
      LoggedFineObj s' o ∨
      (∃ x, except = .site x ∧ ghost'.latest x = some o ∧
        ∀ e, (∃ b ∈ bodyBlocks p e, x ∈ instrsOf p b) →
          ghost'.instEpoch o = ghost'.allocEpoch x ∧
          ghost'.allocEpoch x ≤ ghost'.epoch e ∧
          HolderPlace p R' s' w)) :
    ∃ h' : Inv p s', h'.R = R' ∧ h'.ghost = ghost' ∧ h'.a = a' := by
  have hprov : ∀ w T, Holder p h.R s h.a w T → ∀ except,
      SilentExcept a' T except → ∀ o, T (.obj o) →
      ∃ q, h.a.prov o q := by
    intro w T hholder except hsil o ht
    exact h.provTokens w T hholder a'
      (Or.inr (Or.inl ⟨except, hsil⟩)) o ht
  have hholderFine : ∀ w T', Holder p R' s' a' w T' → ∀ except,
      SilentExcept a' T' except → ∀ o bobj, w = .obj o →
      T' (.obj bobj) → ValToken p R' s'.iv w (.obj bobj) →
      LoggedFineObj s' o ∨
        ((bobj = except ∨ mayAlias p bobj except = true) ∧
          ¬ TokenSilent a' (.obj except) ∧
          R' o except) := by
    intro w T' hholder' except hsil o bobj hw htok hval
    obtain ⟨hor, -, -, -⟩ := horigin w T' hholder'
    rcases hor with ⟨T, hholder, hsub, htokexists⟩ | hdirect
    · exact hholderFine_old w T T' except o bobj hholder' hholder hsub
        htokexists hsil hw htok hval
    · exact hdirect.1 except hsil o bobj hw htok hval
  refine ⟨{ R := R'
            ghost := ghost'
            a := a'
            alpha := ⟨halphaVals, halphaDefs, ?_, halphaAddress,
              halphaRoot, halphaCells⟩
            alphaPoint := halphaPoint
            a_le := ha_le
            aClosed := hclosed
            pointValid := hpointValid
            aliasComplete := haliasComplete
            unknownUnique := hunknownUnique
            unknownOrigin := hunknownOrigin
            siteOrigin := hsiteOrigin
            rootRel := hrootRel
            defsOperandOK := hdefsOperandOK
            defsShape := hdefsShape
            defsOrigin := hdefsOrigin
            snapShape := hsnapShape
            deferShape := hdeferShape
            frameVals := hframeVals
            framePersist := hframePersist
            frameOriginValid := hframeOriginValid
            topBody := htopBody
            stackBody := hstackBody
            execBefore := hexecBefore
            allocExec := hallocExec
            latestRel := hlatestRel
            uniqueAddrHolder := fun addrId c hstrong w T w' T'
              _ _ _ _ inst _ inst' _ hw hw' _ _ hval hval' => by
              subst hw
              subst hw'
              exact hstrongStoreUnique addrId c hstrong inst inst'
                hval.1 hval'.1
            strongStoreUnique := hstrongStoreUnique
            exceptionLatest := ?_
            chainLatest := hchainLatest
            provAll := hprovAll
            funcRegion := hfuncRegion
            frameRegion := hframeRegion
            provNonempty := ?_
            provTokens := ?_
            provPoint := hprovPoint
            holderFine := hholderFine
            holderFineCurrent := hholderFineCurrent
            exceptionLatestCurrent := hexceptionLatestCurrent
            valsCurrentToken := hvalsCurrentToken
            alphaCellsToken := halphaCellsToken
            holderFine2 := ?_
            exceptionLatest2 := ?_
            holderReach := ?_
            rootHolderDefs := hrootHolderDefs }, rfl, rfl, rfl⟩
  · intro w T' hholder' hsil o aobj hw htok hval
    rcases hholderFine w T' hholder' aobj
      (fun t ht => Or.inr (hsil t ht)) o aobj hw htok hval with
      hfine | ⟨-, hnotsil, -⟩
    · exact hfine
    · exact absurd (hsil (.obj aobj) htok) hnotsil
  · intro w T' hholder' except hsil hnotsil o hw hval hstrong
    obtain ⟨hor, -, -, -⟩ := horigin w T' hholder'
    rcases hor with ⟨T, hholder, hsub, htokexists⟩ | hdirect
    · exact hexception_old w T T' except o hholder' hholder hsub htokexists
        hsil hnotsil hw hval hstrong
    · exact hdirect.2 except hsil hnotsil o hw hval hstrong
  · intro w T' aobj hholder' o hw htok hval
    obtain ⟨-, -, -, hprov'⟩ := horigin w T' hholder'
    exact hprov' o aobj htok hw hval
  · intro w T' hholder' a₁ hkind o htok
    obtain ⟨-, -, hprov', -⟩ := horigin w T' hholder'
    exact hprov' a₁ hkind o htok
  · intro w T' hholder' except hsil o bobj hw htok hval
    rcases horigin2 w T' hholder' with
      ⟨T, hholder, hsub, htokexists⟩ | hdirect
    · exact hholderFine2_old w T T' except o bobj hholder'
        hholder hsub htokexists hsil hw htok hval
    · exact hdirect.1 except hsil o bobj hw htok hval
  · intro w T' hholder' except hsil hnotsil o hw hval hstrong
    rcases horigin2 w T' hholder' with
      ⟨T, hholder, hsub, htokexists⟩ | hdirect
    · exact hexception2_old w T T' except o hholder'
        hholder hsub htokexists hsil hnotsil hw hval hstrong
    · exact hdirect.2 except hsil hnotsil o hw hval hstrong
  · intro w T' hholder' hkind t ht
    obtain ⟨-, hreach, -, -⟩ := horigin w T' hholder'
    exact hreach a' hkind t ht

/-- A sequential step whose relation and heap may have grown. -/
theorem Inv.transport_sequential_R {p : Prog} (hwf : p.wf = true)
    (hshape : Shape p) {s s' : CState} (h : Inv p s)
    {x : Nat} {R' : Nat → AObj → Prop} {ghost' : Ghost}
    (hval_mono : ∀ w t,
      ((∃ v, v ≠ x ∧ s'.defs v ∧ w = s'.env v) ∨
        (∃ f ∈ s'.frames, ∃ v, f.defs v ∧ w = f.env v) ∨
        (∃ m e env defs v, s'.defs m ∧
          p.ops[m]? = some (Op.mkClosure e) ∧
          s'.env m = .closure e env defs ∧ defs v ∧ w = env v) ∨
        (∃ d ∈ s'.defers, ∃ v, d.2.2 v ∧ w = d.2.1 v) ∨
        ∃ f ∈ s'.frames, ∃ m e env defs v, f.defs m ∧
          p.ops[m]? = some (Op.mkClosure e) ∧
          f.env m = .closure e env defs ∧ defs v ∧ w = env v) →
      ValToken p h.R s.iv w t → ValToken p R' s'.iv w t)
    (haliasComplete : ∀ o a a', R' o a → R' o a' →
      a = a' ∨ mayAlias p a a' = true)
    (hunknownUnique : ∀ o o' origin ty, R' o (.unknown origin ty) →
      R' o' (.unknown origin ty) → o = o')
    (hunknownOrigin : ∀ o origin ty, R' o (.unknown origin ty) →
      ty = .other 0 ∧ p.ops[origin]? = some (.root false))
    (hsiteOrigin : ∀ o x, R' o (.site x) →
      (∃ ei recv fresh, p.ops[x]? = some (.call ei recv fresh)) ∨
      p.ops[x]? = some (.root true))
    (hstrongStoreUnique : ∀ addrId c, strongStore p addrId = some c →
      ∀ inst inst', R' inst c.obj → R' inst' c.obj → inst = inst')
    (hx : (instrsOf p s.blk)[s.idx]? = some x)
    (hblk' : s'.blk = s.blk) (hidx' : s'.idx = s.idx + 1)
    (hiv' : s'.iv = s.iv) (hframes' : s'.frames = s.frames)
    (hdeferShape : ∀ d ∈ s'.defers, ∃ m : Nat,
      p.ops[m]? = some (Op.mkClosure d.1) ∧
      (∃ b i x : Nat, (instrsOf p b)[i]? = some x ∧
        p.ops[x]? = some (Op.deferFn d.1)) ∧
      ∀ v, d.2.2 v → capturedBy p d.1 v = true ∧
        ∃ known inst, p.ops[v]? = some (.root known) ∧
          d.2.1 v = .addr inst [] ∧ R' inst (rootObj v known))
    (hdefer_origin : ∀ d ∈ s'.defers, d ∈ s.defers ∨
      ∃ m, m ≠ x ∧ p.ops[m]? = some (Op.mkClosure d.1) ∧
        s.defs m ∧ s.env m = .closure d.1 d.2.1 d.2.2)
    (hdefs_old : ∀ v, s.defs v → s'.defs v)
    (hdefs_new : ∀ v, s'.defs v → s.defs v ∨ v = x ∨
      ∃ param arg, p.ops[x]? = some (.litCall param arg) ∧
        v = param)
    (henv_ne : ∀ v, v ≠ x →
      (∀ param arg, p.ops[x]? = some (.litCall param arg) →
        v ≠ param) → s'.env v = s.env v)
    (hle : ∀ o q, h.a.prov o q →
      (abstractStates p (s.blk, s.idx + 1)).prov o q)
    (hholderFine_old : ∀ w T T' except o bobj,
      Holder p R' s' (abstractStates p (s.blk, s.idx + 1)) w T' →
      Holder p h.R s h.a w T → (∀ t, T t → T' t) →
      (∃ tok, T tok ∧ ValToken p h.R s.iv w tok) →
      SilentExcept (abstractStates p (s.blk, s.idx + 1)) T' except →
      w = .obj o → T' (.obj bobj) →
      ValToken p R' s'.iv w (.obj bobj) →
      LoggedFineObj s' o ∨
        ((bobj = except ∨ mayAlias p bobj except = true) ∧
          ¬ TokenSilent (abstractStates p (s.blk, s.idx + 1))
            (.obj except) ∧
          R' o except))
    (hexception_old : ∀ w T T' except o,
      Holder p R' s' (abstractStates p (s.blk, s.idx + 1)) w T' →
      Holder p h.R s h.a w T → (∀ t, T t → T' t) →
      (∃ tok, T tok ∧ ValToken p h.R s.iv w tok) →
      SilentExcept (abstractStates p (s.blk, s.idx + 1)) T' except →
      ¬ TokenSilent (abstractStates p (s.blk, s.idx + 1))
        (.obj except) →
      w = .obj o →
      ValToken p R' s'.iv w (.obj except) → StrongAObj p except →
      LoggedFineObj s' o ∨
      (∃ x, except = .site x ∧ ghost'.latest x = some o ∧
        ∀ e, (∃ b ∈ bodyBlocks p e, x ∈ instrsOf p b) →
          ghost'.instEpoch o = ghost'.allocEpoch x ∧
          ghost'.allocEpoch x ≤ ghost'.epoch e ∧
          HolderPlace p R' s' w) ∨
      (∃ origin ty, except = .unknown origin ty) ∨
      (abstractStates p (s.blk, s.idx + 1)).prov except .unknown)
    (hholderFine2_old : ∀ w T T' except o bobj,
      Holder2 p R' s' (abstractStates p (s.blk, s.idx + 1)) w T' →
      Holder2 p h.R s h.a w T → (∀ t, T t → T' t) →
      (∃ tok, T tok ∧ ValToken p h.R s.iv w tok) →
      SilentExcept (abstractStates p (s.blk, s.idx + 1)) T' except →
      w = .obj o → T' (.obj bobj) →
      ValToken p R' s'.iv w (.obj bobj) →
      LoggedFineObj s' o ∨
        ((bobj = except ∨ mayAlias p bobj except = true) ∧
          ¬ TokenSilent (abstractStates p (s.blk, s.idx + 1))
            (.obj except) ∧ R' o except))
    (hexception2_old : ∀ w T T' except o,
      Holder2 p R' s' (abstractStates p (s.blk, s.idx + 1)) w T' →
      Holder2 p h.R s h.a w T → (∀ t, T t → T' t) →
      (∃ tok, T tok ∧ ValToken p h.R s.iv w tok) →
      SilentExcept (abstractStates p (s.blk, s.idx + 1)) T' except →
      ¬ TokenSilent (abstractStates p (s.blk, s.idx + 1))
        (.obj except) →
      w = .obj o → ValToken p R' s'.iv w (.obj except) →
      StrongAObj p except →
      LoggedFineObj s' o ∨
      (∃ x, except = .site x ∧ ghost'.latest x = some o ∧
        ∀ e, (∃ b ∈ bodyBlocks p e, x ∈ instrsOf p b) →
          ghost'.instEpoch o = ghost'.allocEpoch x ∧
          ghost'.allocEpoch x ≤ ghost'.epoch e ∧
          HolderPlace p R' s' w) ∨
      (∃ origin ty, except = .unknown origin ty) ∨
      (abstractStates p (s.blk, s.idx + 1)).prov except .unknown)
    (hprovAll : ∀ o, ∃ q,
      (abstractStates p (s.blk, s.idx + 1)).prov o q)
    (hsnap : ∀ m e, p.ops[m]? = some (Op.mkClosure e) → s'.defs m →
      ∃ env defs, s'.env m = .closure e env defs ∧
        ∀ v, defs v → capturedBy p e v = true ∧ s'.defs v ∧
          ∃ known inst, p.ops[v]? = some (.root known) ∧
            env v = .addr inst [] ∧ R' inst (rootObj v known))
    (hdefsShape_x : s'.defs x →
      (∀ b k, p.ops[x]? ≠ some (.fieldAddr b k)) ∧
      ∀ b ix, p.ops[x]? ≠ some (.indexAddr b ix))
    (hrootRel : ∀ r known inst, p.ops[r]? = some (.root known) →
      s'.defs r → s'.env r = .addr inst [] →
      R' inst (rootObj r known))
    (halphaVals_new : ∀ v, v = x ∨
        (∃ param arg, p.ops[x]? = some (.litCall param arg) ∧
          v = param) →
      s'.defs v → ∃ t, ValToken p R' s'.iv (s'.env v) t ∧
        (abstractStates p (s.blk, s.idx + 1)).vals v t)
    (halphaDefs_new : ∀ v, v = x ∨
        (∃ param arg, p.ops[x]? = some (.litCall param arg) ∧
          v = param) →
      (abstractStates p (s.blk, s.idx + 1)).defs v)
    (horigin_new : ∀ w T, Holder p R' s'
        (abstractStates p (s.blk, s.idx + 1)) w T →
        (∃ v, (v = x ∨ ∃ param arg,
            p.ops[x]? = some (.litCall param arg) ∧ v = param) ∧
          s'.defs v ∧ w = s'.env v ∧
          T = (abstractStates p (s.blk, s.idx + 1)).vals v) ∨
        (∃ m e env defs v known, m = x ∧ s'.defs m ∧
          p.ops[m]? = some (Op.mkClosure e) ∧
          s'.env m = .closure e env defs ∧ defs v ∧
          p.ops[v]? = some (.root known) ∧ w = env v ∧
          T = (abstractStates p (e, 0)).vals v) ∨
        (∃ c inst path, T =
            (abstractStates p (s.blk, s.idx + 1)).cells c ∧
          R' inst c.obj ∧ PathCorr s'.iv path c.path ∧
          s'.cells (inst, path) = some w ∧
          LoadableCell p R' s' inst c) →
        (∃ T₀, Holder p h.R s h.a w T₀ ∧ (∀ t, T₀ t → T t) ∧
          ∃ tok, T₀ tok ∧ ValToken p h.R s.iv w tok) ∨
        HolderDirect p R' s'
          (abstractStates p (s.blk, s.idx + 1)) ghost' w T)
    (horigin_new2 : ∀ w T, Holder2 p R' s'
        (abstractStates p (s.blk, s.idx + 1)) w T →
        (∃ v, (v = x ∨ ∃ param arg,
            p.ops[x]? = some (.litCall param arg) ∧ v = param) ∧
          s'.defs v ∧ w = s'.env v ∧
          T = (abstractStates p (s.blk, s.idx + 1)).vals v) ∨
        (∃ m e env defs v known, m = x ∧ s'.defs m ∧
          p.ops[m]? = some (Op.mkClosure e) ∧
          s'.env m = .closure e env defs ∧ defs v ∧
          p.ops[v]? = some (.root known) ∧ w = env v ∧
          T = (abstractStates p (e, 0)).vals v) ∨
        (∃ c inst path, T =
            (abstractStates p (s.blk, s.idx + 1)).cells c ∧
          R' inst c.obj ∧ PathCorr s'.iv path c.path ∧
          s'.cells (inst, path) = some w) →
        (∃ T₀, Holder2 p h.R s h.a w T₀ ∧ (∀ t, T₀ t → T t) ∧
          ∃ tok, T₀ tok ∧ ValToken p h.R s.iv w tok) ∨
        HolderDirect p R' s'
          (abstractStates p (s.blk, s.idx + 1)) ghost' w T)
    (halphaAddress : ∀ w T, Holder p R' s'
        (abstractStates p (s.blk, s.idx + 1)) w T → AddressOnly T →
        ∀ inst path, w = .addr inst path →
        ∃ o path', T (.addr ⟨o, path'⟩) ∧
          ValToken p R' s'.iv w (.addr ⟨o, path'⟩) ∧
          (∀ v, s'.cells (inst, path) = some v →
            ∃ t, ValToken p R' s'.iv v t ∧
              (abstractStates p (s.blk, s.idx + 1)).cells
                ⟨o, path'⟩ t) ∧
          (s'.cells (inst, path) = none →
            (abstractStates p (s.blk, s.idx + 1)).cells
                ⟨o, path'⟩ .nil ∨
              (abstractStates p (s.blk, s.idx + 1)).cells
                ⟨o, path'⟩ .unknown))
    (halphaRoot : ∀ r known inst, p.ops[r]? = some (.root known) →
      s'.defs r → s'.env r = .addr inst [] →
      R' inst (rootObj r known) →
      ∀ path path', PathCorr s'.iv path path' →
      (∀ v, s'.cells (inst, path) = some v →
        ∃ t, ValToken p R' s'.iv v t ∧
          (abstractStates p (s.blk, s.idx + 1)).cells
            ⟨rootObj r known, path'⟩ t) ∧
      (s'.cells (inst, path) = none →
        (abstractStates p (s.blk, s.idx + 1)).cells
            ⟨rootObj r known, path'⟩ .nil ∨
          (abstractStates p (s.blk, s.idx + 1)).cells
            ⟨rootObj r known, path'⟩ .unknown))
    (halphaCells : ∀ inst path o path', R' inst o →
      PathCorr s'.iv path path' →
      ∀ w T path₀, Holder2 p R' s'
        (abstractStates p (s.blk, s.idx + 1)) w T →
        w = .addr inst path₀ →
      (∃ o' path'', T (.addr ⟨o', path''⟩) ∧ R' inst o' ∧
        (∀ v, s'.cells (inst, path) = some v →
          ∃ t, ValToken p R' s'.iv v t ∧
            (abstractStates p (s.blk, s.idx + 1)).cells
              ⟨o, path'⟩ t) ∧
        (s'.cells (inst, path) = none →
          (abstractStates p (s.blk, s.idx + 1)).cells
              ⟨o, path'⟩ .nil ∨
            (abstractStates p (s.blk, s.idx + 1)).cells
              ⟨o, path'⟩ .unknown)) ∨
      (T .unknown ∧
        (∀ v, s'.cells (inst, path) = some v →
          ∃ t, ValToken p R' s'.iv v t ∧
            ((abstractStates p (s.blk, s.idx + 1)).cells
                ⟨o, path'⟩ t ∨ t = .unknown)) ∧
        (s'.cells (inst, path) = none →
          (abstractStates p (s.blk, s.idx + 1)).cells
              ⟨o, path'⟩ .nil ∨
            (abstractStates p (s.blk, s.idx + 1)).cells
              ⟨o, path'⟩ .unknown ∨ True)))
    (halphaCellsToken : ∀ inst path o path', R' inst o →
      PathCorr s'.iv path path' →
      (∀ w, s'.cells (inst, path) = some w →
        ∃ t, ValToken p R' s'.iv w t ∧
          (abstractStates p (s.blk, s.idx + 1)).cells ⟨o, path'⟩ t) ∧
      (s'.cells (inst, path) = none →
        (abstractStates p (s.blk, s.idx + 1)).cells ⟨o, path'⟩ .nil ∨
        (abstractStates p (s.blk, s.idx + 1)).cells ⟨o, path'⟩
          .unknown))
    (hexecBefore : ∀ pt, ghost'.exec pt → Before p pt s')
    (hallocExec : ∀ x inst, R' inst (.site x) →
      ∃ pt, ghost'.exec pt ∧ (instrsOf p pt.1)[pt.2]? = some x)
    (hlatestRel : ∀ x inst, ghost'.latest x = some inst →
      R' inst (.site x))
    (hchainLatest : ∀ r x, chainOrigin p p.ops.length r = some x →
      strongObject p x = true → s'.defs r →
      ∀ o, s'.env r = .obj o → ghost'.latest x = some o)
    (hexceptionGhost : ∀ w T' except o,
      Holder p R' s' (abstractStates p (s.blk, s.idx + 1)) w T' →
      SilentExcept (abstractStates p (s.blk, s.idx + 1)) T' except →
      ¬ TokenSilent (abstractStates p (s.blk, s.idx + 1))
        (.obj except) →
      w = .obj o →
      ValToken p R' s'.iv w (.obj except) → StrongAObj p except →
      (∃ x, except = .site x ∧ h.ghost.latest x = some o ∧
        ∀ e, (∃ b ∈ bodyBlocks p e, x ∈ instrsOf p b) →
          h.ghost.instEpoch o = h.ghost.allocEpoch x ∧
          h.ghost.allocEpoch x ≤ h.ghost.epoch e ∧
          HolderPlace p h.R s w) →
      LoggedFineObj s' o ∨
      (∃ x, except = .site x ∧ ghost'.latest x = some o ∧
        ∀ e, (∃ b ∈ bodyBlocks p e, x ∈ instrsOf p b) →
          ghost'.instEpoch o = ghost'.allocEpoch x ∧
          ghost'.allocEpoch x ≤ ghost'.epoch e ∧
          HolderPlace p R' s' w))
    (hexceptionGhost2 : ∀ w T' except o,
      Holder2 p R' s' (abstractStates p (s.blk, s.idx + 1)) w T' →
      SilentExcept (abstractStates p (s.blk, s.idx + 1)) T' except →
      ¬ TokenSilent (abstractStates p (s.blk, s.idx + 1))
        (.obj except) →
      w = .obj o →
      ValToken p R' s'.iv w (.obj except) → StrongAObj p except →
      (∃ x, except = .site x ∧ h.ghost.latest x = some o ∧
        ∀ e, (∃ b ∈ bodyBlocks p e, x ∈ instrsOf p b) →
          h.ghost.instEpoch o = h.ghost.allocEpoch x ∧
          h.ghost.allocEpoch x ≤ h.ghost.epoch e ∧
          HolderPlace p h.R s w) →
      LoggedFineObj s' o ∨
      (∃ x, except = .site x ∧ ghost'.latest x = some o ∧
        ∀ e, (∃ b ∈ bodyBlocks p e, x ∈ instrsOf p b) →
          ghost'.instEpoch o = ghost'.allocEpoch x ∧
          ghost'.allocEpoch x ≤ ghost'.epoch e ∧
          HolderPlace p R' s' w)) :
    ∃ h' : Inv p s', h'.R = R' ∧ h'.ghost = ghost' ∧
      h'.a = abstractStates p (s.blk, s.idx + 1) := by
  have ha_eq : h.a = abstractStates p (s.blk, s.idx) := by
    rcases h.alphaPoint with heq | ⟨hnone, -, -, -, -⟩
    · exact heq
    · rw [hx] at hnone
      cases hnone
  have hframePersist' : ∀ f ∈ s'.frames, ∀ v, f.defs v →
      (abstractStates p (s.blk, s.idx + 1)).defs v ∧
      ∀ t, (abstractStates p (f.blk, f.idx)).vals v t →
        (abstractStates p (s.blk, s.idx + 1)).vals v t := by
    intro f hf v hv
    have hf' : f ∈ s.frames := hframes' ▸ hf
    obtain ⟨hdefs_a, hvals_a⟩ := h.framePersist f hf' v hv
    constructor
    · by_cases hvx : v = x
      · subst hvx
        exact halphaDefs_new v (Or.inl rfl)
      · by_cases hvparam : ∃ param arg,
            p.ops[x]? = some (.litCall param arg) ∧ v = param
        · exact halphaDefs_new v (Or.inr hvparam)
        · apply sequential_defs_le_abstractStates hx
          apply transfer_defs_of
          rw [← ha_eq]
          exact hdefs_a
    · intro t ht
      by_cases hvx : v = x
      · subst hvx
        exact (ValSupport.of_abstract hwf ht).instr_vals_after
          hwf hshape hx
      · by_cases hvparam : ∃ param arg,
            p.ops[x]? = some (.litCall param arg) ∧ v = param
        · obtain ⟨param, arg, hlit, hvparam⟩ := hvparam
          subst hvparam
          obtain ⟨g, rest, hframes⟩ : ∃ g rest,
              s.frames = g :: rest := by
            cases hfr : s.frames with
            | nil => rw [hfr] at hf'; cases hf'
            | cons g rest => exact ⟨g, rest, rfl⟩
          have hsbody := h.topBody g rest hframes
          have hclo : p.cloOf s.blk = true := bodyBlocks_clo hsbody
          have hnot := (hshape.2.2.2.2.2.2.1 s.blk x hclo
            (List.mem_of_getElem? hx)).1 v arg
          exact absurd hlit hnot
        · apply sequential_vals_le_abstractStates hx
          rw [transfer_vals_ne hvx (fun param arg hlit hvparam' =>
            hvparam ⟨param, arg, hlit, hvparam'⟩)]
          rw [← ha_eq]
          exact hvals_a t ht
  have hrootHolderDefs' : ∀ r known,
      p.ops[r]? = some (.root known) →
      (∃ inst, (s'.defs r ∧ s'.env r = .addr inst []) ∨
        (∃ f ∈ s'.frames, f.defs r ∧ f.env r = .addr inst []) ∨
        (∃ d ∈ s'.defers, d.2.2 r ∧ d.2.1 r = .addr inst []) ∨
        (∃ m e env defs, s'.defs m ∧
          p.ops[m]? = some (Op.mkClosure e) ∧
          s'.env m = .closure e env defs ∧ defs r ∧
          env r = .addr inst [])) →
      (abstractStates p (s.blk, s.idx + 1)).defs r := by
    intro r known hr hsrc
    obtain ⟨inst, hsrc⟩ := hsrc
    rcases hsrc with ⟨hdefs, henv⟩ | hsrc | hsrc | hsrc
    · by_cases hrx : r = x
      · subst hrx
        exact halphaDefs_new r (Or.inl rfl)
      · have hrparam : ∀ param arg,
            p.ops[x]? = some (.litCall param arg) → r ≠ param := by
          intro param arg hlit hrparam
          obtain ⟨args, hparam, -⟩ := Prog.wf_lit hwf hlit
          rw [← hrparam] at hparam
          rw [hr] at hparam
          cases hparam
        apply sequential_defs_le_abstractStates hx
        apply transfer_defs_of
        rw [← ha_eq]
        apply h.rootHolderDefs r known hr
        have hdefs_old : s.defs r := by
          rcases hdefs_new r hdefs with hdefs_old | hrx' |
            hrparam'
          · exact hdefs_old
          · exact absurd hrx' hrx
          · obtain ⟨param, arg, hlit, hcon⟩ := hrparam'
            exact absurd hcon (hrparam param arg hlit)
        exact ⟨inst, Or.inl ⟨hdefs_old,
          by rw [henv_ne r hrx hrparam] at henv; exact henv⟩⟩
    · obtain ⟨f, hf, hdefs, henv⟩ := hsrc
      apply sequential_defs_le_abstractStates hx
      apply transfer_defs_of
      rw [← ha_eq]
      apply h.rootHolderDefs r known hr
      exact ⟨inst, Or.inr (Or.inl ⟨f, hframes' ▸ hf, hdefs, henv⟩)⟩
    · obtain ⟨d, hd, hdefs, henv⟩ := hsrc
      rcases hdefer_origin d hd with hd_old |
        ⟨m, hmx, hm, hdefs_m, henv_m⟩
      · apply sequential_defs_le_abstractStates hx
        apply transfer_defs_of
        rw [← ha_eq]
        apply h.rootHolderDefs r known hr
        exact ⟨inst, Or.inr (Or.inr (Or.inl
          ⟨d, hd_old, hdefs, henv⟩))⟩
      · obtain ⟨env, defs, henv', hshape'⟩ :=
          hsnap m d.1 hm (hdefs_old m hdefs_m)
        have hmparam : ∀ param arg,
            p.ops[x]? = some (.litCall param arg) → m ≠ param := by
          intro param arg hlit hmparam
          obtain ⟨args, hparam, -⟩ := Prog.wf_lit hwf hlit
          rw [← hmparam] at hparam
          rw [hm] at hparam
          cases hparam
        have henv_old : s'.env m = .closure d.1 d.2.1 d.2.2 := by
          rw [henv_ne m hmx hmparam, henv_m]
        rw [henv_old] at henv'
        cases henv'
        obtain ⟨-, hdefs_r, -⟩ := hshape' r hdefs
        by_cases hrx : r = x
        · subst hrx
          exact halphaDefs_new r (Or.inl rfl)
        · by_cases hrparam : ∃ param arg,
              p.ops[x]? = some (.litCall param arg) ∧ r = param
          · exact halphaDefs_new r (Or.inr hrparam)
          · apply sequential_defs_le_abstractStates hx
            apply transfer_defs_of
            rw [← ha_eq]
            apply h.alpha.2.1
            rcases hdefs_new r hdefs_r with hdefs_old | hrx' |
              hrparam'
            · exact hdefs_old
            · exact absurd hrx' hrx
            · exact absurd hrparam' hrparam
    · obtain ⟨m, e, env, defs, hdefs, hm, henv, hdefsr, henvr⟩ :=
        hsrc
      obtain ⟨env', defs', henv', hshape'⟩ := hsnap m e hm hdefs
      rw [henv] at henv'
      cases henv'
      obtain ⟨-, hdefs_r, -⟩ := hshape' r hdefsr
      by_cases hrx : r = x
      · subst hrx
        exact halphaDefs_new r (Or.inl rfl)
      · by_cases hrparam : ∃ param arg,
            p.ops[x]? = some (.litCall param arg) ∧ r = param
        · exact halphaDefs_new r (Or.inr hrparam)
        · apply sequential_defs_le_abstractStates hx
          apply transfer_defs_of
          rw [← ha_eq]
          apply h.alpha.2.1
          rcases hdefs_new r hdefs_r with hdefs_old | hrx' |
            hrparam'
          · exact hdefs_old
          · exact absurd hrx' hrx
          · exact absurd hrparam' hrparam
  have halphaDefs' : ∀ v, s'.defs v →
      (abstractStates p (s.blk, s.idx + 1)).defs v := by
    intro v hv
    rcases hdefs_new v hv with hv_old | hvx | hvparam
    · apply sequential_defs_le_abstractStates hx
      apply transfer_defs_of
      rw [← ha_eq]
      exact h.alpha.2.1 v hv_old
    · exact halphaDefs_new v (Or.inl hvx)
    · exact halphaDefs_new v (Or.inr hvparam)
  have halphaVals' : ∀ v, s'.defs v →
      ∃ t, ValToken p R' s'.iv (s'.env v) t ∧
        (abstractStates p (s.blk, s.idx + 1)).vals v t := by
    intro v hv
    by_cases hvx : v = x
    · exact halphaVals_new v (Or.inl hvx) hv
    · by_cases hvparam : ∃ param arg,
          p.ops[x]? = some (.litCall param arg) ∧ v = param
      · exact halphaVals_new v (Or.inr hvparam) hv
      · have hv_old : s.defs v := by
          rcases hdefs_new v hv with hv_old | hvx' | hvparam'
          · exact hv_old
          · exact absurd hvx' hvx
          · exact absurd hvparam' hvparam
        obtain ⟨t, ht, ha⟩ := h.alpha.1 v hv_old
        refine ⟨t, ?_, sequential_vals_le_abstractStates hx ?_⟩
        · rw [henv_ne v hvx (fun param arg hlit hvparam' =>
            hvparam ⟨param, arg, hlit, hvparam'⟩), hiv']
          have hmono := hval_mono _ _ (Or.inl ⟨v, hvx, hv, by rw [henv_ne v hvx (fun param arg hlit hvparam' => hvparam ⟨param, arg, hlit, hvparam'⟩)]⟩) ht
          rw [hiv'] at hmono
          exact hmono
        · rw [transfer_vals_ne hvx (fun param arg hlit hvparam' =>
            hvparam ⟨param, arg, hlit, hvparam'⟩), ← ha_eq]
          exact ha
  have hreach' : ∀ w T, Holder p R' s'
      (abstractStates p (s.blk, s.idx + 1)) w T → ∀ t, T t →
      HolderReachTok p (abstractStates p (s.blk, s.idx + 1)) T t :=
    fun w T hholder t ht => holderReachTok_of_fields hwf
      (closed_abstractStates p (s.blk, s.idx + 1)) halphaDefs'
      hsnap hdeferShape
      hframePersist' hrootHolderDefs' hholder ht
  have horigin : ∀ w T', Holder p R' s'
      (abstractStates p (s.blk, s.idx + 1)) w T' →
      ((∃ T, Holder p h.R s h.a w T ∧ (∀ t, T t → T' t) ∧
        (∃ tok, T tok ∧ ValToken p h.R s.iv w tok)) ∨
        HolderDirect p R' s'
          (abstractStates p (s.blk, s.idx + 1)) ghost' w T') ∧
        (∀ a₁ : AState,
          (SilentCapable a₁ T' ∨
            (∃ except, SilentExcept a₁ T' except) ∨
            AddressOnly T') →
          ∀ t, T' t → HolderReachTok p
            (abstractStates p (s.blk, s.idx + 1)) T' t) ∧
        (∀ a₁ : AState,
          (SilentCapable a₁ T' ∨
            (∃ except, SilentExcept a₁ T' except) ∨
            AddressOnly T') →
          ∀ o, T' (.obj o) → ∃ q,
            (abstractStates p (s.blk, s.idx + 1)).prov o q) ∧
        (∀ o bobj, T' (.obj bobj) → w = .obj o →
          ValToken p R' s'.iv w (.obj bobj) → ∃ q,
            (abstractStates p (s.blk, s.idx + 1)).prov bobj q) := by
    intro w T' hholder
    have hreach : ∀ a₁ : AState,
        (SilentCapable a₁ T' ∨
          (∃ except, SilentExcept a₁ T' except) ∨
          AddressOnly T') →
        ∀ t, T' t → HolderReachTok p
          (abstractStates p (s.blk, s.idx + 1)) T' t :=
      fun a₁ _ t ht => hreach' w T' hholder t ht
    have hprov : ∀ a₁ : AState,
        (SilentCapable a₁ T' ∨
          (∃ except, SilentExcept a₁ T' except) ∨
          AddressOnly T') →
        ∀ o, T' (.obj o) → ∃ q,
          (abstractStates p (s.blk, s.idx + 1)).prov o q :=
      fun a₁ _ o _ => hprovAll o
    have hprov2 : ∀ o bobj, T' (.obj bobj) → w = .obj o →
        ValToken p R' s'.iv w (.obj bobj) → ∃ q,
          (abstractStates p (s.blk, s.idx + 1)).prov bobj q :=
      fun o bobj _ _ _ => hprovAll bobj
    cases hholder with
    | env hdefs hok =>
      rename_i v
      by_cases hvnew : v = x ∨ ∃ param arg,
          p.ops[x]? = some (.litCall param arg) ∧ v = param
      · obtain hor :=
          horigin_new _ _ (Holder.env hdefs hok)
            (Or.inl ⟨v, hvnew, hdefs, rfl, rfl⟩)
        exact ⟨hor, hreach, hprov, hprov2⟩
      · have hvx : v ≠ x := fun hcon => hvnew (Or.inl hcon)
        have hvparam : ∀ param arg,
            p.ops[x]? = some (.litCall param arg) → v ≠ param :=
          fun param arg hlit hcon =>
            hvnew (Or.inr ⟨param, arg, hlit, hcon⟩)
        have hv_old : s.defs v := by
          rcases hdefs_new v hdefs with hv_old | hvx' | hvparam'
          · exact hv_old
          · exact absurd hvx' hvx
          · obtain ⟨param, arg, hlit, hcon⟩ := hvparam'
            exact absurd hcon (hvparam param arg hlit)
        have hok_old : operandOK p s.blk v := hblk' ▸ hok
        refine ⟨Or.inl ⟨h.a.vals v, ?_, ?_, ?_⟩, hreach, hprov, hprov2⟩
        · rw [henv_ne v hvx hvparam]
          exact Holder.env hv_old hok_old
        · intro t ht
          apply sequential_vals_le_abstractStates hx
          rw [transfer_vals_ne hvx hvparam, ← ha_eq]
          exact ht
        · obtain ⟨tok, ht, ha⟩ := h.alpha.1 v hv_old
          exact ⟨tok, ha, by rw [henv_ne v hvx hvparam]; exact ht⟩
    | cell hR hpath hcell hload =>
      rename_i cc inst path
      obtain hor :=
        horigin_new _ _ (Holder.cell hR hpath hcell hload)
          (Or.inr (Or.inr ⟨cc, inst, path, rfl, hR, hpath, hcell, hload⟩))
      exact ⟨hor, hreach, hprov, hprov2⟩
    | frame hf hdefs hok =>
      rename_i f v
      have hf' : f ∈ s.frames := hframes' ▸ hf
      refine ⟨Or.inl ⟨_, Holder.frame hf' hdefs hok, fun t ht => ht, ?_⟩, hreach, hprov, hprov2⟩
      exact h.holder_token_exists (Holder.frame hf' hdefs hok)
    | defer hd hdefs hr =>
      rename_i d v known
      rcases hdefer_origin d hd with hd_old |
        ⟨m, hmx, hm, hdefs_m, henv_m⟩
      · refine ⟨Or.inl ⟨_, Holder.defer hd_old hdefs hr,
          fun t ht => ht, ?_⟩, hreach, hprov, hprov2⟩
        exact h.holder_token_exists (Holder.defer hd_old hdefs hr)
      · refine ⟨Or.inl ⟨_, Holder.snap hdefs_m hm henv_m hdefs hr,
          fun t ht => ht, ?_⟩, hreach, hprov, hprov2⟩
        exact h.holder_token_exists
          (Holder.snap hdefs_m hm henv_m hdefs hr)
    | snap hdefs hm henv hdefs' hr =>
      rename_i m e v env defs known
      by_cases hmx : m = x
      · obtain hor :=
          horigin_new _ _
            (Holder.snap hdefs hm henv hdefs' hr)
            (Or.inr (Or.inl ⟨m, e, env, defs, v, known, hmx,
              hdefs, hm, henv, hdefs', hr, rfl, rfl⟩))
        exact ⟨hor, hreach, hprov, hprov2⟩
      · have hmparam : ∀ param arg,
            p.ops[x]? = some (.litCall param arg) → m ≠ param := by
          intro param arg hlit hmparam
          obtain ⟨args, hparam, -⟩ := Prog.wf_lit hwf hlit
          rw [← hmparam] at hparam
          rw [hm] at hparam
          cases hparam
        have hdefs_old : s.defs m := by
          rcases hdefs_new m hdefs with hdefs_old | hmx' |
            hmparam'
          · exact hdefs_old
          · exact absurd hmx' hmx
          · obtain ⟨param, arg, hlit, hcon⟩ := hmparam'
            exact absurd hcon (hmparam param arg hlit)
        have henv_old : s.env m = .closure e env defs := by
          rw [henv_ne m hmx hmparam] at henv
          exact henv
        refine ⟨Or.inl ⟨_, Holder.snap hdefs_old hm henv_old hdefs' hr,
          fun t ht => ht, ?_⟩, hreach, hprov, hprov2⟩
        exact h.holder_token_exists
          (Holder.snap hdefs_old hm henv_old hdefs' hr)
  have horigin2 : ∀ w T', Holder2 p R' s'
      (abstractStates p (s.blk, s.idx + 1)) w T' →
      (∃ T, Holder2 p h.R s h.a w T ∧ (∀ t, T t → T' t) ∧
        (∃ tok, T tok ∧ ValToken p h.R s.iv w tok)) ∨
        HolderDirect p R' s'
          (abstractStates p (s.blk, s.idx + 1)) ghost' w T' := by
    intro w T' hholder
    cases hholder with
    | env hdefs hok =>
      rename_i v
      by_cases hvnew : v = x ∨ ∃ param arg,
          p.ops[x]? = some (.litCall param arg) ∧ v = param
      · obtain hor :=
          horigin_new2 _ _ (Holder2.env hdefs hok)
            (Or.inl ⟨v, hvnew, hdefs, rfl, rfl⟩)
        exact hor
      · have hvx : v ≠ x := fun hcon => hvnew (Or.inl hcon)
        have hvparam : ∀ param arg,
            p.ops[x]? = some (.litCall param arg) → v ≠ param :=
          fun param arg hlit hcon =>
            hvnew (Or.inr ⟨param, arg, hlit, hcon⟩)
        have hv_old : s.defs v := by
          rcases hdefs_new v hdefs with hv_old | hvx' | hvparam'
          · exact hv_old
          · exact absurd hvx' hvx
          · obtain ⟨param, arg, hlit, hcon⟩ := hvparam'
            exact absurd hcon (hvparam param arg hlit)
        have hok_old : operandOK p s.blk v := hblk' ▸ hok
        refine Or.inl ⟨h.a.vals v, ?_, ?_, ?_⟩
        · rw [henv_ne v hvx hvparam]
          exact Holder2.env hv_old hok_old
        · intro t ht
          apply sequential_vals_le_abstractStates hx
          rw [transfer_vals_ne hvx hvparam, ← ha_eq]
          exact ht
        · obtain ⟨tok, ht, ha⟩ := h.alpha.1 v hv_old
          exact ⟨tok, ha, by rw [henv_ne v hvx hvparam]; exact ht⟩
    | cell hR hpath hcell =>
      rename_i cc inst path
      obtain hor :=
        horigin_new2 _ _ (Holder2.cell hR hpath hcell)
          (Or.inr (Or.inr ⟨cc, inst, path, rfl, hR, hpath, hcell⟩))
      exact hor
    | frame hf hdefs hok =>
      rename_i f v
      have hf' : f ∈ s.frames := hframes' ▸ hf
      refine Or.inl ⟨_, Holder2.frame hf' hdefs hok, fun t ht => ht, ?_⟩
      exact h.holder2_token_exists (Holder2.frame hf' hdefs hok)
    | defer hd hdefs hr =>
      rename_i d v known
      rcases hdefer_origin d hd with hd_old |
        ⟨m, hmx, hm, hdefs_m, henv_m⟩
      · refine Or.inl ⟨_, Holder2.defer hd_old hdefs hr,
          fun t ht => ht, ?_⟩
        exact h.holder2_token_exists (Holder2.defer hd_old hdefs hr)
      · refine Or.inl ⟨_, Holder2.snap hdefs_m hm henv_m hdefs hr,
          fun t ht => ht, ?_⟩
        exact h.holder2_token_exists
          (Holder2.snap hdefs_m hm henv_m hdefs hr)
    | snap hdefs hm henv hdefs' hr =>
      rename_i m e v env defs known
      by_cases hmx : m = x
      · obtain hor :=
          horigin_new2 _ _
            (Holder2.snap hdefs hm henv hdefs' hr)
            (Or.inr (Or.inl ⟨m, e, env, defs, v, known, hmx,
              hdefs, hm, henv, hdefs', hr, rfl, rfl⟩))
        exact hor
      · have hmparam : ∀ param arg,
            p.ops[x]? = some (.litCall param arg) → m ≠ param := by
          intro param arg hlit hmparam
          obtain ⟨args, hparam, -⟩ := Prog.wf_lit hwf hlit
          rw [← hmparam] at hparam
          rw [hm] at hparam
          cases hparam
        have hdefs_old : s.defs m := by
          rcases hdefs_new m hdefs with hdefs_old | hmx' |
            hmparam'
          · exact hdefs_old
          · exact absurd hmx' hmx
          · obtain ⟨param, arg, hlit, hcon⟩ := hmparam'
            exact absurd hcon (hmparam param arg hlit)
        have henv_old : s.env m = .closure e env defs := by
          rw [henv_ne m hmx hmparam] at henv
          exact henv
        refine Or.inl ⟨_, Holder2.snap hdefs_old hm henv_old hdefs' hr,
          fun t ht => ht, ?_⟩
        exact h.holder2_token_exists
          (Holder2.snap hdefs_old hm henv_old hdefs' hr)
  refine h.transport_R (s' := s') (ghost' := ghost')
    (a' := abstractStates p (s.blk, s.idx + 1))
    hle haliasComplete hunknownUnique hunknownOrigin hsiteOrigin
    hstrongStoreUnique hholderFine_old hexception_old
    hholderFine2_old hexception2_old hiv'
    ?_ ?_ ?_ ?_ hrootRel ?_ ?_ ?_ hsnap ?_ ?_
    hframePersist' ?_ ?_ ?_ ?_ hallocExec hlatestRel hchainLatest
    hprovAll ?_ ?_ hrootHolderDefs' horigin halphaVals' halphaDefs'
    halphaAddress halphaRoot halphaCells ?_ ?_ ?_ ?_ horigin2 halphaCellsToken hexceptionGhost hexceptionGhost2
  · left
    rw [hblk', hidx']
  · left
    rw [hblk', hidx']
    exact AState.le_refl _
  · exact closed_abstractStates p (s.blk, s.idx + 1)
  · constructor
    · rw [hblk']
      exact h.pointValid.1
    · rw [hblk', hidx']
      have hlt : s.idx < (instrsOf p s.blk).length :=
        (List.getElem?_eq_some_iff.1 hx).1
      omega
  · intro v hv
    rw [hblk']
    by_cases hvx : v = x
    · subst hvx
      exact operandOK_of_mem_instr hshape h.pointValid.1
        (List.mem_of_getElem? hx)
    · by_cases hvparam : ∃ param arg,
          p.ops[x]? = some (.litCall param arg) ∧ v = param
      · obtain ⟨param, arg, hlit, rfl⟩ := hvparam
        obtain ⟨args, hparam, -⟩ := Prog.wf_lit hwf hlit
        exact operandOK_derived (by
          unfold isDerivedOp
          simp only [hparam])
      · have hv_old : s.defs v := by
          rcases hdefs_new v hv with hv_old | hvx' | hvparam'
          · exact hv_old
          · exact absurd hvx' hvx
          · exact absurd hvparam' hvparam
        exact h.defsOperandOK v hv_old
  · intro v hv
    by_cases hvx : v = x
    · subst hvx
      exact hdefsShape_x hv
    · by_cases hvparam : ∃ param arg,
          p.ops[x]? = some (.litCall param arg) ∧ v = param
      · obtain ⟨param, arg, hlit, rfl⟩ := hvparam
        obtain ⟨args, hparam, -⟩ := Prog.wf_lit hwf hlit
        constructor
        · intro b k hcon
          rw [hparam] at hcon
          cases hcon
        · intro b ix hcon
          rw [hparam] at hcon
          cases hcon
      · have hv_old : s.defs v := by
          rcases hdefs_new v hv with hv_old | hvx' | hvparam'
          · exact hv_old
          · exact absurd hvx' hvx
          · exact absurd hvparam' hvparam
        exact h.defsShape v hv_old
  · intro v hv
    rw [hblk']
    by_cases hvx : v = x
    · subst hvx
      exact Or.inr (Or.inl ⟨s.blk, regionSame_refl hshape
        h.pointValid.1, Or.inl (List.mem_of_getElem? hx)⟩)
    · by_cases hvparam : ∃ param arg,
          p.ops[x]? = some (.litCall param arg) ∧ v = param
      · obtain ⟨param, arg, hlit, hvparam⟩ := hvparam
        subst hvparam
        obtain ⟨args, hparam, -⟩ := Prog.wf_lit hwf hlit
        refine Or.inr (Or.inr ⟨args, hparam, ?_⟩)
        cases hclo : p.cloOf s.blk with
        | false => rfl
        | true =>
          have hnot := (hshape.2.2.2.2.2.2.1 s.blk x hclo
            (List.mem_of_getElem? hx)).1 v arg
          exact absurd hlit hnot
      · have hv_old : s.defs v := by
          rcases hdefs_new v hv with hv_old | hvx' | hvparam'
          · exact hv_old
          · exact absurd hvx' hvx
          · exact absurd hvparam' hvparam
        exact h.defsOrigin v hv_old
  · exact hdeferShape
  · intro f hf
    have hf' : f ∈ s.frames := hframes' ▸ hf
    rw [hiv']
    obtain ⟨hblk, hidx, hprov, hvals, hsnapf, horigin⟩ :=
      h.frameVals f hf'
    refine ⟨hblk, hidx, hprov, fun v hv => ?_, fun m e hm hdefs => ?_,
      horigin⟩
    · obtain ⟨⟨t, ht, ha⟩, hdefs', hok, hshape1, hshape2⟩ :=
        hvals v hv
      refine ⟨⟨t, ?_, ha⟩, hdefs', hok, hshape1, hshape2⟩
      have hmono := hval_mono _ _ (Or.inr (Or.inl ⟨f, hf, v, hv, rfl⟩)) ht
      rw [hiv'] at hmono
      exact hmono
    · obtain ⟨env, defs, henv, hshape'⟩ := hsnapf m e hm hdefs
      refine ⟨env, defs, henv, fun v hv => ?_⟩
      obtain ⟨hcap, hdefsv, known, inst, hr, henvv, hR⟩ :=
        hshape' v hv
      refine ⟨hcap, hdefsv, known, inst, hr, henvv, ?_⟩
      have hmono := hval_mono (.addr inst [])
        (.addr ⟨rootObj v known, []⟩)
        (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨f, hf, m, e, env, defs, v, hdefs, hm, henv, hv, henvv.symm⟩))))
        ⟨hR, PathCorr.nil⟩
      exact hmono.1
  · intro f hf
    exact h.frameOriginValid f (hframes' ▸ hf)
  · intro f rest hframes
    rw [hblk']
    exact h.topBody f rest (hframes' ▸ hframes)
  · intro f g rest hframes
    exact h.stackBody f g rest (hframes' ▸ hframes)
  · exact hexecBefore
  · intro hframes
    rw [hblk']
    exact h.funcRegion (hframes' ▸ hframes)
  · intro f hframes
    exact h.frameRegion f (hframes' ▸ hframes)
  · intro w T hholder a₁ hkind
    constructor
    · intro v _ _ _ o _
      rw [hblk', hidx']
      exact hprovAll o
    · intro c inst path _ _ _ _ o _
      rw [hblk', hidx']
      exact hprovAll o

  · intro _ v hdefs hok except hsil o bobj henv htok hval
    rw [hblk', hidx'] at hsil htok
    have hholder' : Holder p R' s'
        (abstractStates p (s.blk, s.idx + 1)) (s'.env v)
        ((abstractStates p (s.blk, s.idx + 1)).vals v) :=
      Holder.env hdefs hok
    obtain ⟨hor, -, -, -⟩ := horigin _ _ hholder'
    rcases hor with ⟨T, hholder, hsub, htokexists⟩ | hdirect
    · exact hholderFine_old _ T _ except o bobj hholder' hholder
        hsub htokexists hsil henv htok hval
    · exact hdirect.1 except hsil o bobj henv htok hval
  · intro _ v hdefs hok except hsil hnotsil o henv hval hstrong
    rw [hblk', hidx'] at hsil
    have hholder' : Holder p R' s'
        (abstractStates p (s.blk, s.idx + 1)) (s'.env v)
        ((abstractStates p (s.blk, s.idx + 1)).vals v) :=
      Holder.env hdefs hok
    obtain ⟨hor, -, -, -⟩ := horigin _ _ hholder'
    rcases hor with ⟨T, hholder, hsub, htokexists⟩ | hdirect
    · exact hexception_old _ T _ except o hholder' hholder hsub
        htokexists hsil hnotsil henv hval hstrong
    · exact hdirect.2 except hsil hnotsil o henv hval hstrong

  · intro _
    rw [hblk', hidx']
    exact ⟨fun v hv => ⟨halphaVals' v hv, halphaDefs' v hv⟩,
      hprovAll⟩

/-- Making a variable preserves the invariant: the fresh instance is
related to the variable's site alone, its cells read nil, and no old
holder mentioned it. -/

theorem Inv.step_root {p : Prog} (hwf : p.wf = true)
    (hshape : Shape p) {s : CState} (h : Inv p s)
    {x inst : Nat}
    (hx : (instrsOf p s.blk)[s.idx]? = some x)
    (hop : p.ops[x]? = some (.root true))
    (hunused : Unused s inst) :
    ∃ h' : Inv p { s with
        idx := s.idx + 1,
        env := fun y => if y = x then .addr inst [] else s.env y,
        defs := fun y => s.defs y ∨ y = x },
      h'.R = (fun o a => (o ≠ inst ∧ h.R o a) ∨
        (o = inst ∧ a = .site x)) ∧
      h'.ghost = { h.ghost.seqExec (s.blk, s.idx) with
        latest := fun y => if y = x then some inst
          else if h.ghost.latest y = some inst then none
          else h.ghost.latest y } ∧
      h'.a = abstractStates p (s.blk, s.idx + 1) := by
  have ha_eq : h.a = abstractStates p (s.blk, s.idx) := by
    rcases h.alphaPoint with heq | ⟨hnone, -, -, -, -⟩
    · exact heq
    · rw [hx] at hnone
      cases hnone
  obtain ⟨hheap_none, hcells_none, henv_mention, hcell_mention,
    hframe_mention, hdefer_mention⟩ := hunused
  have hclo : p.cloOf s.blk = false := by
    have hwfClo : p.wfClo = true := by
      unfold Prog.wf at hwf
      simp only [Bool.and_eq_true] at hwf
      exact hwf.1.2
    unfold Prog.wfClo at hwfClo
    simp only [Bool.and_eq_true, List.all_eq_true] at hwfClo
    obtain ⟨blk, hblk⟩ : ∃ blk, p.blocks[s.blk]? = some blk :=
      ⟨p.blocks[s.blk]'h.pointValid.1, by
        rw [List.getElem?_eq_getElem h.pointValid.1]⟩
    have hblk_mem : blk ∈ p.blocks := by
      have hlt := h.pointValid.1
      have := List.getElem_mem hlt
      rw [List.getElem?_eq_getElem hlt] at hblk
      cases hblk
      exact this
    have h1 := hwfClo.1.2 blk hblk_mem
    have hx_mem : x ∈ blk.instrs := by
      have hx' := hx
      unfold instrsOf at hx'
      rw [hblk] at hx'
      simp only [Option.map_some, Option.getD_some] at hx'
      exact List.mem_of_getElem? hx'
    have h2 := h1.2 x hx_mem
    rw [hop] at h2
    dsimp only [] at h2
    unfold Prog.cloOf
    rw [hblk]
    simp only [Option.any_some]
    simpa using h2
  have hframes : s.frames = [] := by
    cases hf : s.frames with
    | nil => rfl
    | cons f rest =>
      have hbody := h.topBody f rest hf
      have hclo' : p.cloOf s.blk = true := by
        unfold bodyBlocks at hbody
        exact (List.mem_filter.1 hbody).2
      rw [hclo] at hclo'
      cases hclo'
  have hold_site : ∀ o, h.R o (.site x) →
      (p.following s.blk).contains s.blk = true := by
    intro o hR
    obtain ⟨pt, hpt, hxpt⟩ := h.allocExec x o hR
    have hpt_eq : pt = (s.blk, s.idx) := by
      obtain ⟨hb, hi⟩ := hshape.2.2.2.2.2.2.2.1 pt.1 pt.2 s.blk
        s.idx x hxpt hx
      exact Prod.ext hb hi
    subst hpt_eq
    rcases h.execBefore _ hpt with hbefore | ⟨f, hf, -⟩ |
      ⟨e, -, hbody⟩
    · unfold Prog.afterPt at hbefore
      simp only [beq_self_eq_true, Bool.true_and, decide_eq_true_eq,
        Nat.lt_irrefl, false_and, Bool.false_or] at hbefore
      exact hbefore
    · rw [hframes] at hf
      cases hf
    · have hclo' : p.cloOf s.blk = true := by
        unfold bodyBlocks at hbody
        exact (List.mem_filter.1 hbody).2
      rw [hclo] at hclo'
      cases hclo'
  have htransfer : transfer p (abstractStates p (s.blk, s.idx)) x =
      ({ abstractStates p (s.blk, s.idx) with
        cells := fun c t =>
          (abstractStates p (s.blk, s.idx)).cells c t ∨
            (c.obj = .site x ∧ t = .nil) } : AState).setVal x
        (fun t => t = .addr ⟨.site x, []⟩) := by
    unfold transfer
    rw [hop]
  have hprov : ∀ w T, Holder p h.R s h.a w T → ∀ except,
      SilentExcept (abstractStates p (s.blk, s.idx + 1)) T except →
      ∀ o, T (.obj o) → ∃ q, h.a.prov o q :=
    fun w T hholder except hsil o ht =>
      h.provTokens w T hholder _
        (Or.inr (Or.inl ⟨except, hsil⟩)) o ht
  have hle : ∀ o q, h.a.prov o q →
      (abstractStates p (s.blk, s.idx + 1)).prov o q := by
    refine prov_le_next_of_transfer hx ?_ ha_eq ?_
    · intro ei recv fresh hcall
      rw [hop] at hcall
      cases hcall
    · intro o q hq
      rw [htransfer]
      unfold AState.setVal
      rw [← ha_eq]
      exact hq
  have hholder_ne : ∀ w T, Holder p h.R s h.a w T →
      ∀ o, w = .obj o → o ≠ inst := by
    intro w T hholder o hw hcon
    subst hcon
    cases hholder with
    | env hdefs hok =>
      rename_i v
      exact henv_mention v (hw ▸ Mentions.obj)
    | cell hR hpath hcell =>
      rename_i cc inst₀ path₀
      exact hcell_mention _ _ hcell (hw ▸ Mentions.obj)
    | frame hf hdefs hok =>
      rename_i f v
      exact hframe_mention f hf v (hw ▸ Mentions.obj)
    | defer hd hdefs hr =>
      rename_i d v known
      obtain ⟨m, hm, -, hshape'⟩ := h.deferShape d hd
      obtain ⟨-, known', inst', hr', henv, -⟩ := hshape' v hdefs
      rw [henv] at hw
      cases hw
    | snap hdefs hm henv hdefs' hr =>
      rename_i m e v env defs known
      obtain ⟨env', defs', henv', hshape'⟩ := h.snapShape m e hm hdefs
      rw [henv] at henv'
      cases henv'
      obtain ⟨-, -, known', inst', hr', henvv, -⟩ := hshape' v hdefs'
      rw [henvv] at hw
      cases hw

  have hdefBlock_blk : ∀ b, defBlock p x = some b → b = s.blk := by
    intro b hdef
    unfold defBlock at hdef
    cases hpoint : p.pointOf x with
    | none => simp [hpoint] at hdef
    | some pt' =>
      simp only [hpoint, Option.map_some] at hdef
      obtain ⟨blk, hblk, hx'⟩ := Prog.pointOf_instr hpoint
      have hx'' : (instrsOf p pt'.1)[pt'.2]? = some x := by
        unfold instrsOf
        rw [hblk]
        simp only [Option.map_some, Option.getD_some]
        exact hx'
      obtain ⟨hb, -⟩ :=
        hshape.2.2.2.2.2.2.2.1 pt'.1 pt'.2 s.blk s.idx x hx'' hx
      have hdef' : pt'.1 = b := Option.some.inj hdef
      rw [hb] at hdef'
      exact hdef'.symm
  have hstrongObject_false : ∀ o, strongObject p x = true →
      h.R o (.site x) → False := by
    intro o hstrong hR
    have hfollow := hold_site o hR
    unfold strongObject at hstrong
    simp only [Bool.and_eq_true, Bool.not_eq_true] at hstrong
    cases hdef : defBlock p x with
    | none => simp [hdef] at hstrong
    | some b =>
      have hb := hdefBlock_blk b hdef
      subst hb
      simp only [hdef, Bool.and_eq_true, Bool.not_eq_true] at hstrong
      rw [hfollow] at hstrong
      simp at hstrong
  have hstrongStore_site_false : ∀ (a : Nat) (cc : ACell) (o : Nat),
      strongStore p a = some cc → cc.obj = .site x →
      h.R o (.site x) → False := by
    intro a cc o hstrong hcc hR
    obtain ⟨r, path, known, hplace, hr, hcc_eq⟩ :=
      strongStore_place hstrong
    have hrx : r = x ∧ known = true := by
      have h1 := congrArg ACell.obj hcc_eq
      rw [hcc] at h1
      dsimp only [] at h1
      cases known with
      | true =>
        simp only [if_true] at h1
        cases h1
        exact ⟨rfl, rfl⟩
      | false =>
        simp only [Bool.false_eq_true, if_false] at h1
        cases h1
    obtain ⟨rfl, rfl⟩ := hrx
    have hfollow := hold_site o hR
    unfold strongStore at hstrong
    simp only [hplace, hr] at hstrong
    by_cases hexact : exactPath path = true
    · simp only [hexact] at hstrong
      by_cases hcond : (!captured p r && !addrEscapes p r &&
          (match defBlock p r with
           | some b => !(p.following b).contains b
           | none => false)) = true
      · simp only [Bool.and_eq_true, Bool.not_eq_true] at hcond
        cases hdef : defBlock p r with
        | none => simp [hdef] at hcond
        | some b =>
          have hb := hdefBlock_blk b hdef
          subst hb
          simp only [hdef, Bool.and_eq_true, Bool.not_eq_true] at hcond
          rw [hfollow] at hcond
          simp at hcond
      · simp [hcond] at hstrong
        exact hcond (by
          cases hdef : defBlock p r with
          | none => simp [hdef] at hstrong
          | some b =>
            have h2 := hstrong.1.2
            rw [hdef] at h2
            simp only [Bool.not_eq_true, decide_eq_false_iff_not] at h2
            simp [hdef, hstrong.1.1.1, hstrong.1.1.2,
              List.contains_iff_mem, h2])
    · have hexact' : exactPath path = false := by simpa using hexact
      simp only [hexact'] at hstrong
      cases hstrong
  have hholder_ne2 : ∀ w T, Holder2 p h.R s h.a w T →
      ∀ o, w = .obj o → o ≠ inst := by
    intro w T hholder o hw hcon
    subst hcon
    cases hholder with
    | env hdefs hok =>
      rename_i v
      exact henv_mention v (hw ▸ Mentions.obj)
    | cell hR hpath hcell =>
      rename_i cc inst₀ path₀
      exact hcell_mention _ _ hcell (hw ▸ Mentions.obj)
    | frame hf hdefs hok =>
      rename_i f v
      exact hframe_mention f hf v (hw ▸ Mentions.obj)
    | defer hd hdefs hr =>
      rename_i d v known
      obtain ⟨m, hm, -, hshape'⟩ := h.deferShape d hd
      obtain ⟨-, known', inst', hr', henv, -⟩ := hshape' v hdefs
      rw [henv] at hw
      cases hw
    | snap hdefs hm henv hdefs' hr =>
      rename_i m e v env defs known
      obtain ⟨env', defs', henv', hshape'⟩ := h.snapShape m e hm hdefs
      rw [henv] at henv'
      cases henv'
      obtain ⟨-, -, known', inst', hr', henvv, -⟩ := hshape' v hdefs'
      rw [henvv] at hw
      cases hw

  have hdefBlock_blk : ∀ b, defBlock p x = some b → b = s.blk := by
    intro b hdef
    unfold defBlock at hdef
    cases hpoint : p.pointOf x with
    | none => simp [hpoint] at hdef
    | some pt' =>
      simp only [hpoint, Option.map_some] at hdef
      obtain ⟨blk, hblk, hx'⟩ := Prog.pointOf_instr hpoint
      have hx'' : (instrsOf p pt'.1)[pt'.2]? = some x := by
        unfold instrsOf
        rw [hblk]
        simp only [Option.map_some, Option.getD_some]
        exact hx'
      obtain ⟨hb, -⟩ :=
        hshape.2.2.2.2.2.2.2.1 pt'.1 pt'.2 s.blk s.idx x hx'' hx
      have hdef' : pt'.1 = b := Option.some.inj hdef
      rw [hb] at hdef'
      exact hdef'.symm
  have hstrongObject_false : ∀ o, strongObject p x = true →
      h.R o (.site x) → False := by
    intro o hstrong hR
    have hfollow := hold_site o hR
    unfold strongObject at hstrong
    simp only [Bool.and_eq_true, Bool.not_eq_true] at hstrong
    cases hdef : defBlock p x with
    | none => simp [hdef] at hstrong
    | some b =>
      have hb := hdefBlock_blk b hdef
      subst hb
      simp only [hdef, Bool.and_eq_true, Bool.not_eq_true] at hstrong
      rw [hfollow] at hstrong
      simp at hstrong
  have hstrongStore_site_false : ∀ (a : Nat) (cc : ACell) (o : Nat),
      strongStore p a = some cc → cc.obj = .site x →
      h.R o (.site x) → False := by
    intro a cc o hstrong hcc hR
    obtain ⟨r, path, known, hplace, hr, hcc_eq⟩ :=
      strongStore_place hstrong
    have hrx : r = x ∧ known = true := by
      have h1 := congrArg ACell.obj hcc_eq
      rw [hcc] at h1
      dsimp only [] at h1
      cases known with
      | true =>
        simp only [if_true] at h1
        cases h1
        exact ⟨rfl, rfl⟩
      | false =>
        simp only [Bool.false_eq_true, if_false] at h1
        cases h1
    obtain ⟨rfl, rfl⟩ := hrx
    have hfollow := hold_site o hR
    unfold strongStore at hstrong
    simp only [hplace, hr] at hstrong
    by_cases hexact : exactPath path = true
    · simp only [hexact] at hstrong
      by_cases hcond : (!captured p r && !addrEscapes p r &&
          (match defBlock p r with
           | some b => !(p.following b).contains b
           | none => false)) = true
      · simp only [Bool.and_eq_true, Bool.not_eq_true] at hcond
        cases hdef : defBlock p r with
        | none => simp [hdef] at hcond
        | some b =>
          have hb := hdefBlock_blk b hdef
          subst hb
          simp only [hdef, Bool.and_eq_true, Bool.not_eq_true] at hcond
          rw [hfollow] at hcond
          simp at hcond
      · simp [hcond] at hstrong
        exact hcond (by
          cases hdef : defBlock p r with
          | none => simp [hdef] at hstrong
          | some b =>
            have h2 := hstrong.1.2
            rw [hdef] at h2
            simp only [Bool.not_eq_true, decide_eq_false_iff_not] at h2
            simp [hdef, hstrong.1.1.1, hstrong.1.1.2,
              List.contains_iff_mem, h2])
    · have hexact' : exactPath path = false := by simpa using hexact
      simp only [hexact'] at hstrong
      cases hstrong

  refine h.transport_sequential_R hwf hshape ?_ ?_ ?_ ?_ ?_ ?_
    hx rfl rfl rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_

  · intro w t hsource ht
    have hmention : ∀ o, Mentions o w → o ≠ inst := by
      intro o hmen hcon
      subst hcon
      rcases hsource with ⟨v, hvx, -, rfl⟩ |
        ⟨f, hf, v, -, rfl⟩ |
        ⟨m, e, env, defs, v, hdefs_m, hm, henv_m, hdefs_v, rfl⟩ |
        ⟨d, hd, v, -, rfl⟩ |
        ⟨f, hf, m, e, env, defs, v, -, hm, henv_m, -, rfl⟩
      · simp only [hvx, if_false] at hmen
        exact henv_mention v hmen
      · exact hframe_mention f hf v hmen
      · have hmx : m ≠ x := by
          intro hcon
          subst hcon
          rw [hop] at hm
          cases hm
        simp only [hmx, if_false] at henv_m
        exact henv_mention m (henv_m ▸ Mentions.closure hmen)
      · exact hdefer_mention d hd v hmen
      · exact hframe_mention f hf m (henv_m ▸ Mentions.closure hmen)
    cases w with
    | nil => cases t <;> exact ht
    | obj o =>
      cases t with
      | obj aobj =>
        exact Or.inl ⟨hmention o Mentions.obj, ht⟩
      | _ => exact ht
    | addr o path =>
      cases t with
      | addr c =>
        exact ⟨Or.inl ⟨hmention o (Mentions.addr path), ht.1⟩, ht.2⟩
      | _ => exact ht
    | ctx fresh => cases t <;> exact ht
    | closure e env defs =>
      cases t with
      | obj aobj =>
        cases aobj with
        | site y => exact ht
        | unknown origin ty => exact ht
      | _ => exact ht
  · intro o a a' hRa hRa'
    rcases hRa with ⟨hne, hRa⟩ | ⟨rfl, rfl⟩
    · rcases hRa' with ⟨-, hRa'⟩ | ⟨hcon, -⟩
      · exact h.aliasComplete o a a' hRa hRa'
      · exact absurd hcon hne
    · rcases hRa' with ⟨hne, -⟩ | ⟨-, rfl⟩
      · exact absurd rfl hne
      · exact Or.inl rfl
  · intro o o' origin ty hR hR'
    rcases hR with ⟨-, hR⟩ | ⟨-, hcon⟩
    · rcases hR' with ⟨-, hR'⟩ | ⟨-, hcon⟩
      · exact h.unknownUnique o o' origin ty hR hR'
      · cases hcon
    · cases hcon
  · intro o origin ty hR
    rcases hR with ⟨-, hR⟩ | ⟨-, hcon⟩
    · exact h.unknownOrigin o origin ty hR
    · cases hcon
  · intro o y hR
    rcases hR with ⟨-, hR⟩ | ⟨-, hcon⟩
    · exact h.siteOrigin o y hR
    · cases hcon
      exact Or.inr hop
  · intro addrId cc hstrong inst₁ inst₂ hR₁ hR₂
    rcases hR₁ with ⟨hne₁, hR₁⟩ | ⟨rfl, hcc⟩
    · rcases hR₂ with ⟨hne₂, hR₂⟩ | ⟨rfl, hcc'⟩
      · exact h.strongStoreUnique addrId cc hstrong inst₁ inst₂
          hR₁ hR₂
      · rw [hcc'] at hR₁
        exact absurd (hstrongStore_site_false addrId cc inst₁
          hstrong hcc' hR₁) (by simp)
    · rcases hR₂ with ⟨hne₂, hR₂⟩ | ⟨rfl, -⟩
      · rw [hcc] at hR₂
        exact absurd (hstrongStore_site_false addrId cc inst₂
          hstrong hcc hR₂) (by simp)
      · rfl
  · intro d hd
    obtain ⟨m, hm, hdefer, hshape'⟩ := h.deferShape d hd
    refine ⟨m, hm, hdefer, fun v hv => ?_⟩
    obtain ⟨hcap, known, inst', hr, henv, hR⟩ := hshape' v hv
    refine ⟨hcap, known, inst', hr, henv, Or.inl ⟨?_, hR⟩⟩
    intro hcon
    subst hcon
    exact hdefer_mention d hd v (henv ▸ Mentions.addr [])
  · intro d hd
    exact Or.inl hd
  · intro v hv
    exact Or.inl hv
  · intro v hv
    rcases hv with hv | rfl
    · exact Or.inl hv
    · exact Or.inr (Or.inl rfl)
  · intro v hvx _
    simp only [hvx, if_false]
  · exact hle
  · intro w T T' except o bobj hholder' hholder hsub htokexists hsil hw htok
      hval
    have ho : o ≠ inst := hholder_ne w T hholder o hw
    have hval' : ValToken p h.R s.iv w (.obj bobj) := by
      rw [hw] at hval ⊢
      rcases hval with ⟨-, hval⟩ | ⟨hcon, -⟩
      · exact hval
      · exact absurd hcon ho
    rcases h.holderFine_of_le hle hprov hholder hsub htokexists hsil
      hw htok hval' with hfine | ⟨halias, hnotsil, hR⟩
    · exact Or.inl hfine
    · exact Or.inr ⟨halias, hnotsil, Or.inl ⟨ho, hR⟩⟩
  · intro w T T' except o hholder' hholder hsub htokexists hsil hnotsil
      hw hval hstrong
    have ho : o ≠ inst := hholder_ne w T hholder o hw
    have hval' : ValToken p h.R s.iv w (.obj except) := by
      rw [hw] at hval ⊢
      rcases hval with ⟨-, hval⟩ | ⟨hcon, -⟩
      · exact hval
      · exact absurd hcon ho
    rcases h.exceptionLatest_of_le hle hprov hholder hsub htokexists
      hsil hnotsil hw hval' hstrong with hfine |
      ⟨y, rfl, hlatest, hepoch⟩ | hunk
    · exact Or.inl hfine
    · refine Or.inr (Or.inl ⟨y, rfl, ?_, fun e he => ?_⟩)
      · by_cases hyx : y = x
        · subst hyx
          exact absurd (hstrongObject_false o hstrong
            (h.latestRel y o hlatest)) (by simp)
        · simp only [hyx, if_false]
          by_cases hly : h.ghost.latest y = some inst
          · rw [hlatest] at hly
            cases hly
            exact absurd rfl ho
          · simp only [hly, if_false]
            exact hlatest
      · obtain ⟨hinst, halloc, -⟩ := hepoch e he
        refine ⟨hinst, halloc, ?_⟩
        cases hholder' with
        | env hdefs hok =>
          rename_i v
          by_cases hvx : v = x
          · subst hvx
            simp only [if_pos rfl] at hw
            cases hw
          · exact Or.inl ⟨v, hdefs, hok, rfl⟩
        | cell hRcc hpath hcell hload =>
          rename_i cc inst₀ path₀
          exact Or.inr (Or.inl ⟨inst₀, path₀, hcell⟩)
        | frame hf hdefs hok =>
          rename_i f v
          exact Or.inr (Or.inr (Or.inl ⟨f, hf, v, hdefs, hok, rfl⟩))
        | defer hd hdefs hr =>
          rename_i d v known
          exact Or.inr (Or.inr (Or.inr (Or.inl
            ⟨d, hd, v, known, hdefs, hr, rfl⟩)))
        | snap hdefs hm henv hdefs' hr =>
          rename_i m e' v env defs known
          exact Or.inr (Or.inr (Or.inr (Or.inr
            ⟨m, e', env, defs, v, known, hdefs, hm, henv, hdefs', hr,
              rfl⟩)))
    · exact Or.inr (Or.inr hunk)
  · intro w T T' except o bobj hholder' hholder hsub htokexists hsil hw htok
      hval
    have ho : o ≠ inst := hholder_ne2 w T hholder o hw
    have hval' : ValToken p h.R s.iv w (.obj bobj) := by
      rw [hw] at hval ⊢
      rcases hval with ⟨-, hval⟩ | ⟨hcon, -⟩
      · exact hval
      · exact absurd hcon ho
    rcases h.holderFine2_of_le hle (fun w T _ except _ o _ => h.provAll o) hholder hsub htokexists hsil
      hw htok hval' with hfine | ⟨halias, hnotsil, hR⟩
    · exact Or.inl hfine
    · exact Or.inr ⟨halias, hnotsil, Or.inl ⟨ho, hR⟩⟩
  · intro w T T' except o hholder' hholder hsub htokexists hsil hnotsil
      hw hval hstrong
    have ho : o ≠ inst := hholder_ne2 w T hholder o hw
    have hval' : ValToken p h.R s.iv w (.obj except) := by
      rw [hw] at hval ⊢
      rcases hval with ⟨-, hval⟩ | ⟨hcon, -⟩
      · exact hval
      · exact absurd hcon ho
    rcases h.exceptionLatest2_of_le hle (fun w T _ except _ o _ => h.provAll o) hholder hsub htokexists
      hsil hnotsil hw hval' hstrong with hfine |
      ⟨y, rfl, hlatest, hepoch⟩ | hunk | hprov_unknown
    · exact Or.inl hfine
    · refine Or.inr (Or.inl ⟨y, rfl, ?_, fun e he => ?_⟩)
      · by_cases hyx : y = x
        · subst hyx
          exact absurd (hstrongObject_false o hstrong
            (h.latestRel y o hlatest)) (by simp)
        · simp only [hyx, if_false]
          by_cases hly : h.ghost.latest y = some inst
          · rw [hlatest] at hly
            cases hly
            exact absurd rfl ho
          · simp only [hly, if_false]
            exact hlatest
      · obtain ⟨hinst, halloc, -⟩ := hepoch e he
        refine ⟨hinst, halloc, ?_⟩
        cases hholder' with
        | env hdefs hok =>
          rename_i v
          by_cases hvx : v = x
          · subst hvx
            simp only [if_pos rfl] at hw
            cases hw
          · exact Or.inl ⟨v, hdefs, hok, rfl⟩
        | cell hRcc hpath hcell =>
          rename_i cc inst₀ path₀
          exact Or.inr (Or.inl ⟨inst₀, path₀, hcell⟩)
        | frame hf hdefs hok =>
          rename_i f v
          exact Or.inr (Or.inr (Or.inl ⟨f, hf, v, hdefs, hok, rfl⟩))
        | defer hd hdefs hr =>
          rename_i d v known
          exact Or.inr (Or.inr (Or.inr (Or.inl
            ⟨d, hd, v, known, hdefs, hr, rfl⟩)))
        | snap hdefs hm henv hdefs' hr =>
          rename_i m e' v env defs known
          exact Or.inr (Or.inr (Or.inr (Or.inr
            ⟨m, e', env, defs, v, known, hdefs, hm, henv, hdefs', hr,
              rfl⟩)))
    · exact Or.inr (Or.inr (Or.inl hunk))
    · exact Or.inr (Or.inr (Or.inr hprov_unknown))
  · refine provAll_next_of_transfer hx ?_ ha_eq h.provAll
    intro ei recv fresh hcall
    rw [hop] at hcall
    cases hcall
  · intro m e hm hdefs
    have hmx : m ≠ x := by
      intro hcon
      subst hcon
      rw [hop] at hm
      cases hm
    rcases hdefs with hdefs | rfl
    · obtain ⟨env, defs, henv, hshape'⟩ := h.snapShape m e hm hdefs
      refine ⟨env, defs, ?_, fun v hv => ?_⟩
      · simp only [hmx, if_false]
        exact henv
      · obtain ⟨hcap, hdefsv, known, inst', hr, henvv, hR⟩ :=
          hshape' v hv
        refine ⟨hcap, Or.inl hdefsv, known, inst', hr, henvv,
          Or.inl ⟨?_, hR⟩⟩
        intro hcon
        subst hcon
        exact henv_mention m
          (henv ▸ Mentions.closure (henvv ▸ Mentions.addr []))
    · exact absurd rfl hmx
  · intro _
    constructor
    · intro b k hcon
      rw [hop] at hcon
      cases hcon
    · intro b ix hcon
      rw [hop] at hcon
      cases hcon
  · intro r known inst' hr hdefs henv
    by_cases hrx : r = x
    · subst hrx
      rw [hop] at hr
      cases hr
      simp only [if_true] at henv
      cases henv
      exact Or.inr ⟨rfl, rfl⟩
    · rcases hdefs with hdefs | rfl
      · simp only [hrx, if_false] at henv
        refine Or.inl ⟨?_, h.rootRel r known inst' hr hdefs henv⟩
        intro hcon
        subst hcon
        exact henv_mention r (henv ▸ Mentions.addr [])
      · exact absurd rfl hrx
  · intro v hvnew _
    rcases hvnew with rfl | ⟨param, arg, hlit, rfl⟩
    · refine ⟨.addr ⟨.site v, []⟩, ?_,
        sequential_vals_le_abstractStates hx ?_⟩
      · simp only [if_true]
        exact ⟨Or.inr ⟨rfl, rfl⟩, PathCorr.nil⟩
      · rw [htransfer]
        unfold AState.setVal
        simp only [if_pos rfl, if_true]
    · rw [hop] at hlit
      cases hlit
  · intro v hvnew
    apply sequential_defs_le_abstractStates hx
    rw [htransfer]
    unfold AState.setVal
    rcases hvnew with rfl | ⟨param, arg, hlit, rfl⟩
    · exact Or.inr rfl
    · rw [hop] at hlit
      cases hlit
  · intro w T hholder hcase
    rcases hcase with ⟨v, hvnew, hdefs, hw, hT⟩ |
      ⟨m, e, env, defs, v, known, rfl, hdefs, hm, henv, hdefs',
        hr, hw, hT⟩ |
      ⟨cc, inst₀, path₀, hT, hRcc, hpath, hcell, hload⟩
    · rcases hvnew with rfl | ⟨param, arg, hlit, rfl⟩
      · refine Or.inr ⟨?_, ?_⟩
        · intro except hsil o bobj hw' htok hval
          have hw2 : w = CVal.addr inst [] := by
            rw [hw]
            show (if v = v then CVal.addr inst [] else s.env v) = _
            simp
          rw [hw2] at hw'
          exact False.elim (CVal.noConfusion hw')
        · intro except hsil hnotsil o hw' hval hstrong
          have hw2 : w = CVal.addr inst [] := by
            rw [hw]
            show (if v = v then CVal.addr inst [] else s.env v) = _
            simp
          rw [hw2] at hw'
          exact False.elim (CVal.noConfusion hw')
      · rw [hop] at hlit
        cases hlit
    · rw [hop] at hm
      cases hm
    · have hload_old : LoadableCell p h.R s inst₀ cc := by
        obtain ⟨r, known, hr, hdefs, henv, hRr, hobj⟩ := hload
        have hrx : r ≠ x := by
          intro hcon
          subst hcon
          simp only [if_pos rfl] at henv
          cases henv
          rw [hcells_none] at hcell
          cases hcell
        rcases hdefs with hdefs | rfl
        · simp only [hrx, if_false] at henv
          refine ⟨r, known, hr, hdefs, henv, ?_, hobj⟩
          rcases hRr with ⟨-, hRr⟩ | ⟨rfl, -⟩
          · exact hRr
          · exact False.elim (henv_mention r (henv ▸ Mentions.addr []))
        · exact absurd rfl hrx
      have hRcc_old : h.R inst₀ cc.obj := by
        rcases hRcc with ⟨-, hRcc⟩ | ⟨rfl, hcc⟩
        · exact hRcc
        · exfalso
          rw [hcells_none] at hcell
          cases hcell
      refine Or.inl ⟨h.a.cells cc,
        Holder.cell hRcc_old hpath hcell hload_old, ?_, ?_⟩
      · intro t ht
        rw [hT]
        apply sequential_cells_le_abstractStates hx
        rw [htransfer, ← ha_eq]
        unfold AState.setVal
        exact Or.inl ht
      · exact h.holder_token_exists
          (Holder.cell hRcc_old hpath hcell hload_old)
  · intro w T hholder hcase
    rcases hcase with ⟨v, hvnew, hdefs, hw, hT⟩ |
      ⟨m, e, env, defs, v, known, rfl, hdefs, hm, henv, hdefs',
        hr, hw, hT⟩ |
      ⟨cc, inst₀, path₀, hT, hRcc, hpath, hcell⟩
    · rcases hvnew with rfl | ⟨param, arg, hlit, rfl⟩
      · refine Or.inr ⟨?_, ?_⟩
        · intro except hsil o bobj hw' htok hval
          have hw2 : w = CVal.addr inst [] := by
            rw [hw]
            show (if v = v then CVal.addr inst [] else s.env v) = _
            simp
          rw [hw2] at hw'
          exact False.elim (CVal.noConfusion hw')
        · intro except hsil hnotsil o hw' hval hstrong
          have hw2 : w = CVal.addr inst [] := by
            rw [hw]
            show (if v = v then CVal.addr inst [] else s.env v) = _
            simp
          rw [hw2] at hw'
          exact False.elim (CVal.noConfusion hw')
      · rw [hop] at hlit
        cases hlit
    · rw [hop] at hm
      cases hm
    · have hRcc_old : h.R inst₀ cc.obj := by
        rcases hRcc with ⟨-, hRcc⟩ | ⟨rfl, hcc⟩
        · exact hRcc
        · exfalso
          rw [hcells_none] at hcell
          cases hcell
      refine Or.inl ⟨h.a.cells cc,
        Holder2.cell hRcc_old hpath hcell, ?_, ?_⟩
      · intro t ht
        rw [hT]
        apply sequential_cells_le_abstractStates hx
        rw [htransfer, ← ha_eq]
        unfold AState.setVal
        exact Or.inl ht
      · exact h.holder2_token_exists
          (Holder2.cell hRcc_old hpath hcell)
  · intro w T hholder haddrOnly inst₀ path₀ hw
    by_cases hinst : inst₀ = inst
    · subst hinst
      have hpath : path₀ = [] := by
        cases hholder with
        | env hdefs hok =>
          rename_i v
          by_cases hvx : v = x
          · subst hvx
            simp only [if_pos rfl] at hw
            cases hw
            rfl
          · simp only [hvx, if_false] at hw
            exact absurd (henv_mention v
              (hw ▸ Mentions.addr path₀)) (by simp)
        | cell hRcc hpath hcell =>
          rename_i path₁ cc inst₁
          exact absurd (hcell_mention _ _ hcell
            (hw ▸ Mentions.addr path₀)) (by simp)
        | frame hf hdefs hok =>
          rename_i f v
          exact absurd (hframe_mention f hf v
            (hw ▸ Mentions.addr path₀)) (by simp)
        | defer hd hdefs hr =>
          rename_i d v known
          exact absurd (hdefer_mention d hd v
            (hw ▸ Mentions.addr path₀)) (by simp)
        | snap hdefs hm henv hdefs' hr =>
          rename_i m e v env defs known
          have hmx : m ≠ x := by
            intro hcon
            subst hcon
            rw [hop] at hm
            cases hm
          simp only [hmx, if_false] at henv
          exact absurd (henv_mention m
            (henv ▸ Mentions.closure (hw ▸ Mentions.addr path₀)))
            (by simp)
      subst hpath
      refine ⟨.site x, [], ?_, by rw [hw]; exact ⟨Or.inr ⟨rfl, rfl⟩, PathCorr.nil⟩,
        ?_, ?_⟩
      · cases hholder with
        | env hdefs hok =>
          rename_i v
          by_cases hvx : v = x
          · subst hvx
            apply sequential_vals_le_abstractStates hx
            rw [htransfer]
            unfold AState.setVal
            simp only [if_pos rfl, if_true]
          · simp only [hvx, if_false] at hw
            exact absurd (henv_mention v
              (hw ▸ Mentions.addr [])) (by simp)
        | cell hRcc hpath hcell =>
          rename_i cc inst₁ path₁
          exact absurd (hcell_mention _ _ hcell
            (hw ▸ Mentions.addr [])) (by simp)
        | frame hf hdefs hok =>
          rename_i f v
          exact absurd (hframe_mention f hf v
            (hw ▸ Mentions.addr [])) (by simp)
        | defer hd hdefs hr =>
          rename_i d v known
          exact absurd (hdefer_mention d hd v
            (hw ▸ Mentions.addr [])) (by simp)
        | snap hdefs hm henv hdefs' hr =>
          rename_i m e v env defs known
          have hmx : m ≠ x := by
            intro hcon
            subst hcon
            rw [hop] at hm
            cases hm
          simp only [hmx, if_false] at henv
          exact absurd (henv_mention m
            (henv ▸ Mentions.closure (hw ▸ Mentions.addr [])))
            (by simp)
      · intro w' hcell'
        rw [hcells_none] at hcell'
        cases hcell'
      · intro hcell'
        refine Or.inl ?_
        apply sequential_cells_le_abstractStates hx
        rw [htransfer]
        unfold AState.setVal
        exact Or.inr ⟨rfl, rfl⟩
    · have horigin : ∃ T₀, Holder p h.R s h.a w T₀ ∧
          ∀ t, T₀ t → T t := by
        cases hholder with
        | env hdefs hok =>
          rename_i v
          by_cases hvx : v = x
          · subst hvx
            simp only [if_pos rfl] at hw
            cases hw
            exact absurd rfl hinst
          · rcases hdefs with hdefs | rfl
            · refine ⟨h.a.vals v, ?_, ?_⟩
              · simp only [hvx, if_false]
                exact Holder.env hdefs hok
              · intro t ht
                apply sequential_vals_le_abstractStates hx
                rw [htransfer, ← ha_eq]
                unfold AState.setVal
                simp only [hvx, if_false]
                exact ht
            · exact absurd rfl hvx
        | cell hRcc hpath hcell hload =>
          rename_i cc inst₁ path₁
          have hRcc_old : h.R inst₁ cc.obj := by
            rcases hRcc with ⟨-, hRcc⟩ | ⟨rfl, -⟩
            · exact hRcc
            · exfalso
              rw [hcells_none] at hcell
              cases hcell
          refine ⟨h.a.cells cc,
            Holder.cell hRcc_old hpath hcell (by
              obtain ⟨r, known, hr, hdefs, henv, hRr, hobj⟩ := hload
              refine ⟨r, known, hr, ?_, ?_, ?_, hobj⟩
              · rcases hdefs with hdefs | rfl
                · exact hdefs
                · exfalso
                  dsimp only [] at henv
                  simp only [if_pos rfl] at henv
                  cases henv
                  rw [hcells_none] at hcell
                  cases hcell
              · dsimp only [] at henv
                by_cases hrx : r = x
                · subst hrx
                  simp only [if_pos rfl] at henv
                  cases henv
                  rw [hcells_none] at hcell
                  cases hcell
                · simp only [hrx, if_false] at henv; exact henv
              · rcases hRr with ⟨-, hRr⟩ | ⟨rfl, -⟩
                · exact hRr
                · exfalso; rw [hcells_none] at hcell; cases hcell), ?_⟩
          intro t ht
          apply sequential_cells_le_abstractStates hx
          rw [htransfer, ← ha_eq]
          unfold AState.setVal
          exact Or.inl ht
        | frame hf hdefs hok =>
          rename_i f v
          exact ⟨_, Holder.frame hf hdefs hok, fun t ht => ht⟩
        | defer hd hdefs hr =>
          rename_i d v known
          exact ⟨_, Holder.defer hd hdefs hr, fun t ht => ht⟩
        | snap hdefs hm henv hdefs' hr =>
          rename_i m e v env defs known
          have hmx : m ≠ x := by
            intro hcon
            subst hcon
            rw [hop] at hm
            cases hm
          rcases hdefs with hdefs | rfl
          · have henv_old : s.env m = .closure e env defs := by
              simp only [hmx, if_false] at henv
              exact henv
            exact ⟨_, Holder.snap hdefs hm henv_old hdefs' hr,
              fun t ht => ht⟩
          · exact absurd rfl hmx
      obtain ⟨T₀, hholder₀, hsub⟩ := horigin
      have haddr₀ : AddressOnly T₀ :=
        fun t ht => haddrOnly t (hsub t ht)
      obtain ⟨o, path', htok, hval, hread⟩ :=
        h.alpha.2.2.2.1 w T₀ hholder₀ haddr₀ inst₀ path₀ hw
      rw [hw] at hval
      refine ⟨o, path', hsub _ htok,
        by rw [hw]; exact ⟨Or.inl ⟨hinst, hval.1⟩, hval.2⟩, ?_, ?_⟩
      · intro w' hcell'
        obtain ⟨t, ht, ha⟩ := hread.1 w' hcell'
        refine ⟨t, ?_, ?_⟩
        · cases w' with
          | nil => cases t <;> exact ht
          | obj o' =>
            cases t with
            | obj aobj =>
              refine Or.inl ⟨?_, ht⟩
              intro hcon
              subst hcon
              exact hcell_mention _ _ hcell' Mentions.obj
            | _ => exact ht
          | addr o' path'' =>
            cases t with
            | addr cc =>
              refine ⟨Or.inl ⟨?_, ht.1⟩, ht.2⟩
              intro hcon
              subst hcon
              exact hcell_mention _ _ hcell' (Mentions.addr path'')
            | _ => exact ht
          | ctx fresh => cases t <;> exact ht
          | closure e env defs =>
            cases t with
            | obj aobj =>
              cases aobj with
              | site y => exact ht
              | unknown origin ty => exact ht
            | _ => exact ht
        · apply sequential_cells_le_abstractStates hx
          rw [htransfer, ← ha_eq]
          unfold AState.setVal
          exact Or.inl ha
      · intro hcell'
        rcases hread.2 hcell' with ha | ha
        · refine Or.inl ?_
          apply sequential_cells_le_abstractStates hx
          rw [htransfer, ← ha_eq]
          unfold AState.setVal
          exact Or.inl ha
        · refine Or.inr ?_
          apply sequential_cells_le_abstractStates hx
          rw [htransfer, ← ha_eq]
          unfold AState.setVal
          exact Or.inl ha
  · intro r known inst₀ hr hdefs henv hRr path₀ path' hcorr
    by_cases hrx : r = x
    · subst hrx
      rw [hop] at hr
      cases hr
      simp only [if_true] at henv
      cases henv
      refine ⟨?_, ?_⟩
      · intro w' hcell'
        rw [hcells_none] at hcell'
        cases hcell'
      · intro hcell'
        refine Or.inl ?_
        apply sequential_cells_le_abstractStates hx
        rw [htransfer]
        unfold AState.setVal
        exact Or.inr ⟨rfl, rfl⟩
    · rcases hdefs with hdefs | rfl
      · simp only [hrx, if_false] at henv
        have hRr_old : h.R inst₀ (rootObj r known) := by
          rcases hRr with ⟨-, hRr⟩ | ⟨rfl, hcon⟩
          · exact hRr
          · exfalso
            exact henv_mention r (henv ▸ Mentions.addr [])
        have hread := h.alpha.2.2.2.2.1 r known inst₀ hr hdefs henv
          hRr_old path₀ path' hcorr
        refine ⟨?_, ?_⟩
        · intro w' hcell'
          obtain ⟨t, ht, ha⟩ := hread.1 w' hcell'
          refine ⟨t, ?_, ?_⟩
          · cases w' with
            | nil => cases t <;> exact ht
            | obj o' =>
              cases t with
              | obj aobj =>
                refine Or.inl ⟨?_, ht⟩
                intro hcon
                subst hcon
                exact hcell_mention _ _ hcell' Mentions.obj
              | _ => exact ht
            | addr o' path'' =>
              cases t with
              | addr cc =>
                refine ⟨Or.inl ⟨?_, ht.1⟩, ht.2⟩
                intro hcon
                subst hcon
                exact hcell_mention _ _ hcell' (Mentions.addr path'')
              | _ => exact ht
            | ctx fresh => cases t <;> exact ht
            | closure e env defs =>
              cases t with
              | obj aobj =>
                cases aobj with
                | site y => exact ht
                | unknown origin ty => exact ht
              | _ => exact ht
          · apply sequential_cells_le_abstractStates hx
            rw [htransfer, ← ha_eq]
            unfold AState.setVal
            exact Or.inl ha
        · intro hcell'
          rcases hread.2 hcell' with ha | ha
          · refine Or.inl ?_
            apply sequential_cells_le_abstractStates hx
            rw [htransfer, ← ha_eq]
            unfold AState.setVal
            exact Or.inl ha
          · refine Or.inr ?_
            apply sequential_cells_le_abstractStates hx
            rw [htransfer, ← ha_eq]
            unfold AState.setVal
            exact Or.inl ha
      · exact absurd rfl hrx
  · intro inst₁ pathc o path' hR' hpath w T path₀ hholder hw
    by_cases hinst : inst₁ = inst
    · subst hinst
      rcases hR' with ⟨hne, -⟩ | ⟨-, rfl⟩
      · exact absurd rfl hne
      refine Or.inl ⟨.site x, [], ?_, Or.inr ⟨rfl, rfl⟩, ?_, ?_⟩
      · cases hholder with
        | env hdefs hok =>
          rename_i v
          by_cases hvx : v = x
          · subst hvx
            apply sequential_vals_le_abstractStates hx
            rw [htransfer]
            unfold AState.setVal
            simp only [if_pos rfl, if_true]
          · simp only [hvx, if_false] at hw
            exact absurd (henv_mention v
              (hw ▸ Mentions.addr path₀)) (by simp)
        | cell hRcc hpathcc hcell =>
          rename_i cc inst₂ path₁
          exact absurd (hcell_mention _ _ hcell
            (hw ▸ Mentions.addr path₀)) (by simp)
        | frame hf hdefs hok =>
          rename_i f v
          exact absurd (hframe_mention f hf v
            (hw ▸ Mentions.addr path₀)) (by simp)
        | defer hd hdefs hr =>
          rename_i d v known
          exact absurd (hdefer_mention d hd v
            (hw ▸ Mentions.addr path₀)) (by simp)
        | snap hdefs hm henv hdefs' hr =>
          rename_i m e v env defs known
          have hmx : m ≠ x := by
            intro hcon
            subst hcon
            rw [hop] at hm
            cases hm
          simp only [hmx, if_false] at henv
          exact absurd (henv_mention m
            (henv ▸ Mentions.closure (hw ▸ Mentions.addr path₀)))
            (by simp)
      · intro w' hcell'
        rw [hcells_none] at hcell'
        cases hcell'
      · intro hcell'
        refine Or.inl ?_
        apply sequential_cells_le_abstractStates hx
        rw [htransfer]
        unfold AState.setVal
        exact Or.inr ⟨rfl, rfl⟩
    · have hR : h.R inst₁ o := by
        rcases hR' with ⟨-, hR⟩ | ⟨hcon, -⟩
        · exact hR
        · exact absurd hcon hinst
      have horigin : ∃ T₀, Holder2 p h.R s h.a w T₀ ∧
          ∀ t, T₀ t → T t := by
        cases hholder with
        | env hdefs hok =>
          rename_i v
          by_cases hvx : v = x
          · subst hvx
            simp only [if_pos rfl] at hw
            cases hw
            exact absurd rfl hinst
          · rcases hdefs with hdefs | rfl
            · refine ⟨h.a.vals v, ?_, ?_⟩
              · simp only [hvx, if_false]
                exact Holder2.env hdefs hok
              · intro t ht
                apply sequential_vals_le_abstractStates hx
                rw [htransfer, ← ha_eq]
                unfold AState.setVal
                simp only [hvx, if_false]
                exact ht
            · exact absurd rfl hvx
        | cell hRcc hpathcc hcell =>
          rename_i cc inst₂ path₁
          have hRcc_old : h.R inst₂ cc.obj := by
            rcases hRcc with ⟨-, hRcc⟩ | ⟨rfl, -⟩
            · exact hRcc
            · rw [hcells_none] at hcell
              cases hcell
          refine ⟨h.a.cells cc,
            Holder2.cell hRcc_old hpathcc hcell, ?_⟩
          intro t ht
          apply sequential_cells_le_abstractStates hx
          rw [htransfer, ← ha_eq]
          unfold AState.setVal
          exact Or.inl ht
        | frame hf hdefs hok =>
          rename_i f v
          exact ⟨_, Holder2.frame hf hdefs hok, fun t ht => ht⟩
        | defer hd hdefs hr =>
          rename_i d v known
          exact ⟨_, Holder2.defer hd hdefs hr, fun t ht => ht⟩
        | snap hdefs hm henv hdefs' hr =>
          rename_i m e v env defs known
          have hmx : m ≠ x := by
            intro hcon
            subst hcon
            rw [hop] at hm
            cases hm
          rcases hdefs with hdefs | rfl
          · have henv_old : s.env m = .closure e env defs := by
              simp only [hmx, if_false] at henv
              exact henv
            exact ⟨_, Holder2.snap hdefs hm henv_old hdefs' hr,
              fun t ht => ht⟩
          · exact absurd rfl hmx
      obtain ⟨T₀, hholder₀, hsub⟩ := horigin
      have hval' : ∀ (w' : CVal) (t : Token)
          (hc : s.cells (inst₁, pathc) = some w'),
          ValToken p h.R s.iv w' t →
          ValToken p (fun o a => (o ≠ inst ∧ h.R o a) ∨
            (o = inst ∧ a = .site x)) s.iv w' t := by
        intro w' t hc ht
        cases w' with
        | nil => cases t <;> exact ht
        | obj o' =>
          cases t with
          | obj aobj =>
            refine Or.inl ⟨?_, ht⟩
            intro hcon
            subst hcon
            exact hcell_mention _ _ hc Mentions.obj
          | _ => exact ht
        | addr o' path'' =>
          cases t with
          | addr cc =>
            refine ⟨Or.inl ⟨?_, ht.1⟩, ht.2⟩
            intro hcon
            subst hcon
            exact hcell_mention _ _ hc (Mentions.addr path'')
          | _ => exact ht
        | ctx fresh => cases t <;> exact ht
        | closure e env defs =>
          cases t with
          | obj aobj =>
            cases aobj with
            | site y => exact ht
            | unknown origin ty => exact ht
          | _ => exact ht
      rcases h.alpha.2.2.2.2.2 inst₁ pathc o path' hR hpath w T₀
          path₀ hholder₀ hw with
        ⟨o', path'', htok, hR₀, hsome, hnone⟩ |
        ⟨hunknown, hsome, hnone⟩
      · refine Or.inl ⟨o', path'', hsub _ htok,
          Or.inl ⟨hinst, hR₀⟩, ?_, ?_⟩
        · intro w' hcell'
          obtain ⟨t, ht, ha⟩ := hsome w' hcell'
          refine ⟨t, hval' w' t hcell' ht, ?_⟩
          apply sequential_cells_le_abstractStates hx
          rw [htransfer, ← ha_eq]
          unfold AState.setVal
          exact Or.inl ha
        · intro hcell'
          rcases hnone hcell' with ha | ha
          · refine Or.inl ?_
            apply sequential_cells_le_abstractStates hx
            rw [htransfer, ← ha_eq]
            unfold AState.setVal
            exact Or.inl ha
          · refine Or.inr ?_
            apply sequential_cells_le_abstractStates hx
            rw [htransfer, ← ha_eq]
            unfold AState.setVal
            exact Or.inl ha
      · refine Or.inr ⟨hsub _ hunknown, ?_, ?_⟩
        · intro w' hcell'
          obtain ⟨t, ht, ha⟩ := hsome w' hcell'
          refine ⟨t, hval' w' t hcell' ht, ?_⟩
          rcases ha with ha | rfl
          · refine Or.inl ?_
            apply sequential_cells_le_abstractStates hx
            rw [htransfer, ← ha_eq]
            unfold AState.setVal
            exact Or.inl ha
          · exact Or.inr rfl
        · intro hcell'
          exact Or.inr (Or.inr True.intro)
  · intro inst₁ pathc o path' hR' hpath
    by_cases hinst : inst₁ = inst
    · subst hinst
      obtain ⟨hcon, -⟩ | ⟨-, rfl⟩ := hR'
      · exact absurd rfl hcon
      · refine ⟨fun w hw => ?_, fun hw => ?_⟩
        · rw [hcells_none] at hw
          cases hw
        · refine Or.inl ?_
          apply sequential_cells_le_abstractStates hx
          rw [htransfer, ← ha_eq]
          exact Or.inr ⟨rfl, rfl⟩
    · obtain ⟨hinst', hR⟩ | ⟨hinst', -⟩ := hR'
      · obtain ⟨hsome, hnone⟩ := h.alphaCellsToken inst₁ pathc o
          path' hR hpath
        refine ⟨fun w hw => ?_, fun hw => ?_⟩
        · dsimp only [] at hw
          obtain ⟨t, ht, ha⟩ := hsome w hw
          refine ⟨t, ?_, ?_⟩
          · cases w with
            | nil => cases t <;> exact ht
            | obj o' =>
              cases t with
              | obj bobj =>
                refine Or.inl ⟨?_, ht⟩
                intro hcon
                exact hcell_mention _ _ hw (hcon.symm ▸ Mentions.obj)
              | nil => cases ht
              | addr c => cases ht
              | unknown => exact ht
            | addr inst'' path'' =>
              cases t with
              | addr c =>
                obtain ⟨hR'', hcorr⟩ := ht
                refine ⟨Or.inl ⟨?_, hR''⟩, hcorr⟩
                intro hcon
                exact hcell_mention _ _ hw (hcon.symm ▸ Mentions.addr _)
              | nil => cases ht
              | obj bobj => cases ht
              | unknown => exact ht
            | closure e env defs =>
              cases t with
              | obj bobj => cases bobj with | site x => exact ht | unknown origin ty => cases ht
              | nil => cases ht
              | addr c => cases ht
              | unknown => exact ht
            | ctx k => cases t <;> exact ht
          · apply sequential_cells_le_abstractStates hx
            rw [htransfer, ← ha_eq]
            exact Or.inl ha
        · dsimp only [] at hw
          rcases hnone hw with ha | ha
          · refine Or.inl ?_
            apply sequential_cells_le_abstractStates hx
            rw [htransfer, ← ha_eq]
            exact Or.inl ha
          · refine Or.inr ?_
            apply sequential_cells_le_abstractStates hx
            rw [htransfer, ← ha_eq]
            exact Or.inl ha
      · exact absurd hinst' hinst
  · intro pt hpt
    exact h.execBefore_seqExec (s' := { s with
      idx := s.idx + 1,
      env := fun y => if y = x then .addr inst [] else s.env y,
      defs := fun y => s.defs y ∨ y = x }) rfl rfl rfl pt hpt
  · intro y inst₀ hR
    rcases hR with ⟨-, hR⟩ | ⟨rfl, hcon⟩
    · obtain ⟨pt, hpt, hy⟩ := h.allocExec y inst₀ hR
      exact ⟨pt, Or.inl hpt, hy⟩
    · cases hcon
      exact ⟨(s.blk, s.idx), Or.inr rfl, hx⟩
  · intro y inst₀ hlatest
    by_cases hyx : y = x
    · subst hyx
      simp only [if_true] at hlatest
      cases hlatest
      exact Or.inr ⟨rfl, rfl⟩
    · simp only [hyx, if_false] at hlatest
      by_cases hly : h.ghost.latest y = some inst
      · simp only [hly, if_true] at hlatest
        cases hlatest
      · simp only [hly, if_false] at hlatest
        refine Or.inl ⟨fun hcon => ?_, h.latestRel y inst₀ hlatest⟩
        subst hcon
        exact hly hlatest
  · intro r y hchain hstrong hdefs o henv
    obtain ⟨ei, recv, fresh, hcall⟩ := chainOrigin_call hchain
    have hrx : r ≠ x := by
      intro hcon
      subst hcon
      rw [hop] at hcall
      cases hcall
    rcases hdefs with hdefs | rfl
    · have hlatest := h.chainLatest r y hchain hstrong hdefs o (by
        simp only [hrx, if_false] at henv
        exact henv)
      by_cases hyx : y = x
      · subst hyx
        exact absurd (hstrongObject_false o hstrong
          (h.latestRel y o hlatest)) (by simp)
      · simp only [hyx, if_false]
        by_cases hly : h.ghost.latest y = some inst
        · rw [hlatest] at hly
          cases hly
          simp only [hrx, if_false] at henv
          exact absurd (henv_mention r (henv ▸ Mentions.obj)) (by simp)
        · simp only [hly, if_false]
          exact hlatest
    · exact absurd rfl hrx
  · intro w T' except o hholder hsil hnotsil hw hval hstrong hexc
    obtain ⟨y, rfl, hlatest, hepoch⟩ := hexc
    by_cases hyx : y = x
    · subst hyx
      exact absurd (hstrongObject_false o hstrong
        (h.latestRel y o hlatest)) (by simp)
    · refine Or.inr ⟨y, rfl, ?_, fun e he => ?_⟩
      · simp only [hyx, if_false]
        by_cases hly : h.ghost.latest y = some inst
        · rw [hlatest] at hly
          cases hly
          cases hholder with
          | env hdefs hok =>
            rename_i v
            by_cases hvx : v = x
            · subst hvx
              simp only [if_pos rfl] at hw
              cases hw
            · simp only [hvx, if_false] at hw
              exact absurd (henv_mention v (hw ▸ Mentions.obj)) (by simp)
          | cell hRcc hpath hcell =>
            rename_i cc inst₀ path₀
            exact absurd (hcell_mention _ _ hcell (hw ▸ Mentions.obj))
              (by simp)
          | frame hf hdefs hok =>
            rename_i f v
            exact absurd (hframe_mention f hf v (hw ▸ Mentions.obj))
              (by simp)
          | defer hd hdefs hr =>
            rename_i d v known
            obtain ⟨m, hm, -, hshape'⟩ := h.deferShape d hd
            obtain ⟨-, known', inst', hr', henv, -⟩ := hshape' v hdefs
            rw [henv] at hw
            cases hw
          | snap hdefs hm henv hdefs' hr =>
            rename_i m e' v env defs known
            have hmx : m ≠ x := by
              intro hcon
              subst hcon
              rw [hop] at hm
              cases hm
            simp only [hmx, if_false] at henv
            obtain ⟨env', defs', henv', hshape'⟩ :=
              h.snapShape m e' hm (by
                rcases hdefs with hdefs | rfl
                · exact hdefs
                · exact absurd rfl hmx)
            rw [henv] at henv'
            cases henv'
            obtain ⟨-, -, known', inst', hr', henvv, -⟩ :=
              hshape' v hdefs'
            rw [henvv] at hw
            cases hw
        · simp only [hly, if_false]
          exact hlatest
      · obtain ⟨hinst, halloc, hplace⟩ := hepoch e he
        refine ⟨hinst, halloc, hholder.place⟩

  · intro w T' except o hholder hsil hnotsil hw hval hstrong hexc
    obtain ⟨y, rfl, hlatest, hepoch⟩ := hexc
    by_cases hyx : y = x
    · subst hyx
      exact absurd (hstrongObject_false o hstrong
        (h.latestRel y o hlatest)) (by simp)
    · refine Or.inr ⟨y, rfl, ?_, fun e he => ?_⟩
      · simp only [hyx, if_false]
        by_cases hly : h.ghost.latest y = some inst
        · rw [hlatest] at hly
          cases hly
          cases hholder with
          | env hdefs hok =>
            rename_i v
            by_cases hvx : v = x
            · subst hvx
              simp only [if_pos rfl] at hw
              cases hw
            · simp only [hvx, if_false] at hw
              exact absurd (henv_mention v (hw ▸ Mentions.obj)) (by simp)
          | cell hRcc hpath hcell =>
            rename_i cc inst₀ path₀
            exact absurd (hcell_mention _ _ hcell (hw ▸ Mentions.obj))
              (by simp)
          | frame hf hdefs hok =>
            rename_i f v
            exact absurd (hframe_mention f hf v (hw ▸ Mentions.obj))
              (by simp)
          | defer hd hdefs hr =>
            rename_i d v known
            obtain ⟨m, hm, -, hshape'⟩ := h.deferShape d hd
            obtain ⟨-, known', inst', hr', henv, -⟩ := hshape' v hdefs
            rw [henv] at hw
            cases hw
          | snap hdefs hm henv hdefs' hr =>
            rename_i m e' v env defs known
            have hmx : m ≠ x := by
              intro hcon
              subst hcon
              rw [hop] at hm
              cases hm
            simp only [hmx, if_false] at henv
            obtain ⟨env', defs', henv', hshape'⟩ :=
              h.snapShape m e' hm (by
                rcases hdefs with hdefs | rfl
                · exact hdefs
                · exact absurd rfl hmx)
            rw [henv] at henv'
            cases henv'
            obtain ⟨-, -, known', inst', hr', henvv, -⟩ :=
              hshape' v hdefs'
            rw [henvv] at hw
            cases hw
        · simp only [hly, if_false]
          exact hlatest
      · obtain ⟨hinst, halloc, hplace⟩ := hepoch e he
        refine ⟨hinst, halloc, hholder.place⟩

/-- Every concrete path has the abstract path that names it exactly. -/
theorem PathCorr.exists_exact {iv : Nat → Nat} (path : List CSel) :
    ∃ path', PathCorr iv path path' := by
  induction path with
  | nil => exact ⟨[], PathCorr.nil⟩
  | cons sel path ih =>
    obtain ⟨path', hpath⟩ := ih
    cases sel with
    | f k => exact ⟨.fld k :: path', PathCorr.fld hpath⟩
    | e k => exact ⟨.elem (.const k) :: path', PathCorr.elemConst hpath⟩

/-- A value an unseen call can reach holds a reachable token: either
the unknown token is reachable, which havocs everything, or the value
is held at a `Holder2` place whose tokens are all reachable and one of
which it may hold. The cell case is `Alpha2`'s last clause: the
address holder reads the cell at any path, and the reading token is
reachable through the address token's may-alias cells. A captured root
is reachable by its own address token, defined in the invariant state
by `rootHolderDefs`. -/
theorem Inv.reachTok_of_CReachVal {p : Prog} (hwf : p.wf = true)
    {s : CState} (h : Inv p s) {w : CVal}
    (hw : CReachVal p s w) :
    ReachTok p h.a .unknown ∨
    ∃ T, Holder2 p h.R s h.a w T ∧
      (∀ t, T t → ReachTok p h.a t) ∧
      ∃ t, T t ∧ ValToken p h.R s.iv w t := by
  induction hw with
  | env hdefs =>
    rename_i v
    obtain ⟨t, ht, ha⟩ := h.alpha.1 v hdefs
    refine Or.inr ⟨h.a.vals v,
      Holder2.env hdefs (h.defsOperandOK v hdefs), ?_, t, ha, ht⟩
    intro t' ht'
    exact ReachTok.val (h.alpha.2.1 v hdefs) ht'
  | cell haddr hcell ih =>
    rename_i inst path path₀ w
    rcases ih with hunknown | ⟨T₀, hholder₀, hreach₀, t₀, ht₀, hval₀⟩
    · exact Or.inl hunknown
    cases t₀ with
    | unknown => exact Or.inl (hreach₀ _ ht₀)
    | addr c =>
      obtain ⟨path', hpath'⟩ := PathCorr.exists_exact (iv := s.iv) path
      have hR : h.R inst c.obj := hval₀.1
      rcases h.alpha.2.2.2.2.2 inst path c.obj path' hR hpath'
          (.addr inst path₀) T₀ path₀ hholder₀ rfl with
        ⟨o', path'', htok, hR', hsome, -⟩ |
        ⟨hunknown, -, -⟩
      · obtain ⟨t, ht, ha⟩ := hsome w hcell
        refine Or.inr ⟨h.a.cells ⟨c.obj, path'⟩,
          Holder2.cell hR hpath' hcell, ?_, t, ha, ht⟩
        intro t' ht'
        refine ReachTok.cell (hreach₀ _ htok) ?_ ht'
        rcases h.aliasComplete inst o' c.obj hR' hR with rfl | halias
        · exact Or.inl rfl
        · exact Or.inr halias
      · exact Or.inl (hreach₀ _ hunknown)
    | nil => cases hval₀
    | obj a => cases hval₀
  | closureEnv hclosure hdefs_v hdefs_m hm henv_m ih =>
    rename_i e env defs v m
    rcases ih with hunknown | -
    · exact Or.inl hunknown
    obtain ⟨env', defs', henv', hshape'⟩ := h.snapShape m e hm hdefs_m
    rw [henv_m] at henv'
    cases henv'
    obtain ⟨-, hdefs_s, known, inst, hr, henv_v, hR⟩ :=
      hshape' v hdefs_v
    have ha_defs : h.a.defs v :=
      h.rootHolderDefs v known hr
        ⟨inst, Or.inr (Or.inr (Or.inr
          ⟨m, e, env, defs, hdefs_m, hm, henv_m, hdefs_v, henv_v⟩))⟩
    refine Or.inr ⟨(abstractStates p (e, 0)).vals v,
      Holder2.snap hdefs_m hm henv_m hdefs_v hr, ?_,
      .addr ⟨rootObj v known, []⟩, ?_, ?_⟩
    · intro t ht
      have ht' : t = .addr ⟨rootObj v known, []⟩ :=
        vals_root_abstractStates hwf hr ht
      subst ht'
      exact root_addr_reach h.aClosed hr ha_defs
    · exact (closed_abstractStates p (e, 0)).1 v _
        (by show derivedVals p (abstractStates p (e, 0)) v _
            unfold derivedVals rootObj
            cases known <;> simp [hr])
    · rw [henv_v]
      exact ⟨hR, PathCorr.nil⟩


/-- An unseen call preserves the invariant: it havocs what it can
reach, and what it changed was reachable, so the provenance of every
object a changed heap may alias and the cell of every instance a
changed cell belongs to join `unknown`. The value it returns holds
the unknown token, and no holder of it is silent. -/
theorem Inv.step_unknown {p : Prog} (hwf : p.wf = true)
    (hshape : Shape p) {s : CState} (h : Inv p s)
    {x : Nat} {v : CVal}
    {heap' : Nat → Option CProv} {cells' : CCell → Option CVal}
    (hx : (instrsOf p s.blk)[s.idx]? = some x)
    (hop : p.ops[x]? = some .unknown)
    (hheap' : ∀ o, heap' o ≠ s.heap o → CReachVal p s (.obj o))
    (hcells' : ∀ c, cells' c ≠ s.cells c →
      ∃ path₀, CReachVal p s (.addr c.1 path₀)) :
    ∃ h' : Inv p { s with
        idx := s.idx + 1,
        env := fun y => if y = x then v else s.env y,
        defs := fun y => s.defs y ∨ y = x,
        heap := heap', cells := cells' },
      h'.R = h.R ∧ h'.ghost = h.ghost.seqExec (s.blk, s.idx) ∧
      h'.a = abstractStates p (s.blk, s.idx + 1) := by
  have ha_eq : h.a = abstractStates p (s.blk, s.idx) := by
    rcases h.alphaPoint with heq | ⟨hnone, -, -, -, -⟩
    · exact heq
    · rw [hx] at hnone
      cases hnone
  have htransfer : transfer p (abstractStates p (s.blk, s.idx)) x =
      ((havoc p (abstractStates p (s.blk, s.idx))).setVal x
        (fun t => t = .unknown)).setCtx x (fun k => k = .other) := by
    unfold transfer
    rw [hop]
  have hle : ∀ o q, h.a.prov o q →
      (abstractStates p (s.blk, s.idx + 1)).prov o q := by
    refine prov_le_next_of_transfer hx ?_ ha_eq ?_
    · intro ei r fresh hcall
      rw [hop] at hcall
      cases hcall
    · intro o q hq
      rw [htransfer, ← ha_eq]
      unfold AState.setCtx AState.setVal havoc
      exact Or.inl hq
  have hprov : ∀ w T, Holder p h.R s h.a w T → ∀ except,
      SilentExcept (abstractStates p (s.blk, s.idx + 1)) T except →
      ∀ o, T (.obj o) → ∃ q, h.a.prov o q :=
    fun w T hholder except hsil o htok =>
      h.provTokens w T hholder _ (Or.inr (Or.inl ⟨except, hsil⟩)) o htok
  have hprov_unknown : ∀ o, CReachVal p s (.obj o) →
      ∀ bobj, h.R o bobj →
      (abstractStates p (s.blk, s.idx + 1)).prov bobj .unknown := by
    intro o hreach bobj hR
    apply (sequential_le_abstractStates hx (fun ei r fresh hcall => by
      rw [hop] at hcall
      cases hcall)).2.2.1
    rw [htransfer, ← ha_eq]
    unfold AState.setCtx AState.setVal havoc
    refine Or.inr ⟨?_, rfl⟩
    rcases h.reachTok_of_CReachVal hwf hreach with
      hunknown | ⟨T, -, hreachT, t, ht, hval⟩
    · exact Or.inr hunknown
    cases t with
    | unknown => exact Or.inr (hreachT _ ht)
    | obj o' =>
      refine Or.inl ⟨o', hreachT _ ht, ?_⟩
      rcases h.aliasComplete o o' bobj hval hR with rfl | halias
      · exact Or.inl rfl
      · exact Or.inr halias
    | nil => cases hval
    | addr c => cases hval
  have hcell_unknown : ∀ inst path₀, CReachVal p s (.addr inst path₀) →
      ∀ q, h.R inst q.obj →
      (abstractStates p (s.blk, s.idx + 1)).cells q .unknown := by
    intro inst path₀ hreach q hR
    apply sequential_cells_le_abstractStates hx
    rw [htransfer, ← ha_eq]
    unfold AState.setCtx AState.setVal havoc
    refine Or.inr ⟨?_, rfl⟩
    rcases h.reachTok_of_CReachVal hwf hreach with
      hunknown | ⟨T, -, hreachT, t, ht, hval⟩
    · exact Or.inr hunknown
    cases t with
    | unknown => exact Or.inr (hreachT _ ht)
    | addr c =>
      refine Or.inl ⟨c, hreachT _ ht, ?_⟩
      rcases h.aliasComplete inst c.obj q.obj hval.1 hR with
        heq | halias
      · exact Or.inl heq.symm
      · exact Or.inr halias
    | nil => cases hval
    | obj a => cases hval
  have hvals_old : ∀ y, y ≠ x → ∀ t, h.a.vals y t →
      (abstractStates p (s.blk, s.idx + 1)).vals y t := by
    intro y hy t ht
    apply sequential_vals_le_abstractStates hx
    rw [htransfer, ← ha_eq]
    unfold AState.setCtx AState.setVal
    simp only [hy, if_false]
    exact ht
  have hcells_old : ∀ q t, h.a.cells q t →
      (abstractStates p (s.blk, s.idx + 1)).cells q t := by
    intro q t ht
    apply sequential_cells_le_abstractStates hx
    rw [htransfer, ← ha_eq]
    unfold AState.setCtx AState.setVal havoc
    exact Or.inl ht
  have hval_unknown : ∀ w, ValToken p h.R s.iv w .unknown := by
    intro w
    cases w <;> exact True.intro
  have hvals_x_unknown :
      (abstractStates p (s.blk, s.idx + 1)).vals x .unknown := by
    apply sequential_vals_le_abstractStates hx
    rw [htransfer]
    unfold AState.setCtx AState.setVal
    simp only [if_pos rfl, if_true]
  refine h.transport_sequential_R (R' := h.R)
    (ghost' := h.ghost.seqExec (s.blk, s.idx))
    (s' := { s with
        idx := s.idx + 1,
        env := fun y => if y = x then v else s.env y,
        defs := fun y => s.defs y ∨ y = x,
        heap := heap', cells := cells' })
    hwf hshape ?_ h.aliasComplete
    h.unknownUnique h.unknownOrigin h.siteOrigin
    h.strongStoreUnique hx rfl rfl rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_

  · intro w t _ ht
    exact ht
  · exact h.deferShape
  · intro d hd
    exact Or.inl hd
  · intro y hy
    exact Or.inl hy
  · intro y hy
    rcases hy with hy | rfl
    · exact Or.inl hy
    · exact Or.inr (Or.inl rfl)
  · intro y hyx _
    simp only [hyx, if_false]
  · exact hle
  · intro w T T' except o bobj hholder' hholder hsub htokexists hsil
      hw htok hval
    by_cases hheap_eq : heap' o = s.heap o
    · rcases h.holderFine_of_le hle hprov hholder hsub htokexists
          hsil hw htok hval with hfine | hexc
      · refine Or.inl ?_
        unfold LoggedFineObj at hfine ⊢
        dsimp only []
        rw [hheap_eq]
        exact hfine
      · exact Or.inr hexc
    · have hprov_unk := hprov_unknown o (hheap' o hheap_eq) bobj
        (by rw [hw] at hval; exact hval)
      have hnotsil : ¬ TokenSilent
          (abstractStates p (s.blk, s.idx + 1)) (.obj bobj) := by
        intro hsil'
        unfold TokenSilent at hsil'
        rcases hsil' with ⟨-, -, -, -, hnot⟩ |
          ⟨-, -, -, -, -, -, hnot⟩
        · exact hnot hprov_unk
        · exact hnot hprov_unk
      rcases hsil (.obj bobj) htok with heq | hsil'
      · cases heq
        refine Or.inr ⟨Or.inl rfl, hnotsil,
          by rw [hw] at hval; exact hval⟩
      · exact absurd hsil' hnotsil
  · intro w T T' except o hholder' hholder hsub htokexists hsil
      hnotsil hw hval hstrong
    by_cases hheap_eq : heap' o = s.heap o
    · rcases h.exceptionLatest_of_le hle hprov hholder hsub
          htokexists hsil hnotsil hw hval hstrong with
        hfine | hsite | hunk | hprov_unk
      · refine Or.inl ?_
        unfold LoggedFineObj at hfine ⊢
        dsimp only []
        rw [hheap_eq]
        exact hfine
      · obtain ⟨y, rfl, hlatest, hepoch⟩ := hsite
        refine Or.inr (Or.inl ⟨y, rfl, hlatest, fun e he => ?_⟩)
        obtain ⟨hinst, halloc, -⟩ := hepoch e he
        exact ⟨hinst, halloc, hholder'.place⟩
      · exact Or.inr (Or.inr (Or.inl hunk))
      · exact Or.inr (Or.inr (Or.inr hprov_unk))
    · exact Or.inr (Or.inr (Or.inr
        (hprov_unknown o (hheap' o hheap_eq) except
          (by rw [hw] at hval; exact hval))))
  · intro w T T' except o bobj hholder' hholder hsub htokexists hsil
      hw htok hval
    by_cases hheap_eq : heap' o = s.heap o
    · rcases h.holderFine2_of_le hle (fun w T _ except _ o _ => h.provAll o) hholder hsub htokexists
          hsil hw htok hval with hfine | hexc
      · refine Or.inl ?_
        unfold LoggedFineObj at hfine ⊢
        dsimp only []
        rw [hheap_eq]
        exact hfine
      · exact Or.inr hexc
    · have hprov_unk := hprov_unknown o (hheap' o hheap_eq) bobj
        (by rw [hw] at hval; exact hval)
      have hnotsil : ¬ TokenSilent
          (abstractStates p (s.blk, s.idx + 1)) (.obj bobj) := by
        intro hsil'
        unfold TokenSilent at hsil'
        rcases hsil' with ⟨-, -, -, -, hnot⟩ |
          ⟨-, -, -, -, -, -, hnot⟩
        · exact hnot hprov_unk
        · exact hnot hprov_unk
      rcases hsil (.obj bobj) htok with heq | hsil'
      · cases heq
        refine Or.inr ⟨Or.inl rfl, hnotsil,
          by rw [hw] at hval; exact hval⟩
      · exact absurd hsil' hnotsil
  · intro w T T' except o hholder' hholder hsub htokexists hsil
      hnotsil hw hval hstrong
    by_cases hheap_eq : heap' o = s.heap o
    · rcases h.exceptionLatest2_of_le hle (fun w T _ except _ o _ => h.provAll o) hholder hsub
          htokexists hsil hnotsil hw hval hstrong with
        hfine | hsite | hunk | hprov_unk
      · refine Or.inl ?_
        unfold LoggedFineObj at hfine ⊢
        dsimp only []
        rw [hheap_eq]
        exact hfine
      · obtain ⟨y, rfl, hlatest, hepoch⟩ := hsite
        refine Or.inr (Or.inl ⟨y, rfl, hlatest, fun e he => ?_⟩)
        obtain ⟨hinst, halloc, -⟩ := hepoch e he
        exact ⟨hinst, halloc, hholder'.place⟩
      · exact Or.inr (Or.inr (Or.inl hunk))
      · exact Or.inr (Or.inr (Or.inr hprov_unk))
    · exact Or.inr (Or.inr (Or.inr
        (hprov_unknown o (hheap' o hheap_eq) except
          (by rw [hw] at hval; exact hval))))
  · refine provAll_next_of_transfer hx ?_ ha_eq h.provAll
    intro ei r fresh hcall
    rw [hop] at hcall
    cases hcall
  · intro m e hm hdefs
    have hmx : m ≠ x := by
      intro hcon
      subst hcon
      rw [hop] at hm
      cases hm
    rcases hdefs with hdefs | rfl
    · obtain ⟨env, defs, henv, hshape'⟩ := h.snapShape m e hm hdefs
      refine ⟨env, defs, ?_, fun y hy => ?_⟩
      · simp only [hmx, if_false]
        exact henv
      · obtain ⟨hcap, -, known, inst, hr, henv_y, hR⟩ := hshape' y hy
        exact ⟨hcap, Or.inl (hshape' y hy).2.1,
          known, inst, hr, henv_y, hR⟩
    · exact absurd rfl hmx
  · intro _
    constructor <;> intro b k hcon <;> rw [hop] at hcon <;> cases hcon
  · intro r known inst hr hdefs henv
    have hrx : r ≠ x := by
      intro hcon
      subst hcon
      rw [hop] at hr
      cases hr
    rcases hdefs with hdefs | rfl
    · simp only [hrx, if_false] at henv
      exact h.rootRel r known inst hr hdefs henv
    · exact absurd rfl hrx
  · intro y hy _
    rcases hy with rfl | ⟨param, arg, hlit, -⟩
    · refine ⟨.unknown, ?_, hvals_x_unknown⟩
      dsimp only []
      simp only [if_true]
      exact hval_unknown v
    · rw [hop] at hlit
      cases hlit
  · intro y hy
    rcases hy with rfl | ⟨param, arg, hlit, -⟩
    · apply sequential_defs_le_abstractStates hx
      rw [htransfer]
      unfold AState.setCtx AState.setVal
      simp only [if_pos rfl, if_true]
      exact Or.inr True.intro
    · rw [hop] at hlit
      cases hlit
  · intro w T hholder hcase
    rcases hcase with ⟨y, hy, -, hw, hT⟩ |
      ⟨m, e, env, defs, y, known, rfl, -, hm, -, -, -, -, -⟩ |
      ⟨cc, inst₀, path₀, hT, hRcc, hpath, hcell, hload⟩
    · rcases hy with rfl | ⟨param, arg, hlit, -⟩
      · refine Or.inr ⟨?_, ?_⟩
        · intro except hsil o bobj hw' htok hval
          subst hT
          rcases hsil .unknown hvals_x_unknown with hcon | hsil'
          · cases hcon
          · cases hsil'
        · intro except hsil hnotsil o hw' hval hstrong
          subst hT
          rcases hsil .unknown hvals_x_unknown with hcon | hsil'
          · cases hcon
          · cases hsil'
      · rw [hop] at hlit
        cases hlit
    · rw [hop] at hm
      cases hm
    · have hload_old : LoadableCell p h.R s inst₀ cc := by
        obtain ⟨r, known, hr, hdefs, henv, hRr, hobj⟩ := hload
        have hrx : r ≠ x := by
          intro hcon
          subst hcon
          rw [hop] at hr
          cases hr
        rcases hdefs with hdefs | rfl
        · refine ⟨r, known, hr, hdefs, ?_, hRr, hobj⟩
          simp only [hrx, if_false] at henv
          exact henv
        · exact absurd rfl hrx
      by_cases hcell_eq : cells' (inst₀, path₀) = s.cells (inst₀, path₀)
      · refine Or.inl ⟨h.a.cells cc,
          Holder.cell hRcc hpath (by rw [← hcell_eq]; exact hcell)
            hload_old, fun t ht => by
            rw [hT]; exact hcells_old cc t ht, ?_⟩
        exact h.holder_token_exists
          (Holder.cell hRcc hpath (by rw [← hcell_eq]; exact hcell)
            hload_old)
      · obtain ⟨path₁, hreach⟩ := hcells' (inst₀, path₀) hcell_eq
        refine Or.inr ⟨?_, ?_⟩
        · intro except hsil o bobj hw' htok hval
          have hunk : T .unknown := by
            rw [hT]
            exact hcell_unknown inst₀ path₁ hreach cc hRcc
          rcases hsil .unknown hunk with hcon | hsil'
          · cases hcon
          · cases hsil'
        · intro except hsil hnotsil o hw' hval hstrong
          have hunk : T .unknown := by
            rw [hT]
            exact hcell_unknown inst₀ path₁ hreach cc hRcc
          rcases hsil .unknown hunk with hcon | hsil'
          · cases hcon
          · cases hsil'
  · intro w T hholder hcase
    rcases hcase with ⟨y, hy, -, hw, hT⟩ |
      ⟨m, e, env, defs, y, known, rfl, -, hm, -, -, -, -, -⟩ |
      ⟨cc, inst₀, path₀, hT, hRcc, hpath, hcell⟩
    · rcases hy with rfl | ⟨param, arg, hlit, -⟩
      · refine Or.inr ⟨?_, ?_⟩
        · intro except hsil o bobj hw' htok hval
          subst hT
          rcases hsil .unknown hvals_x_unknown with hcon | hsil'
          · cases hcon
          · cases hsil'
        · intro except hsil hnotsil o hw' hval hstrong
          subst hT
          rcases hsil .unknown hvals_x_unknown with hcon | hsil'
          · cases hcon
          · cases hsil'
      · rw [hop] at hlit
        cases hlit
    · rw [hop] at hm
      cases hm
    · by_cases hcell_eq : cells' (inst₀, path₀) = s.cells (inst₀, path₀)
      · refine Or.inl ⟨h.a.cells cc,
          Holder2.cell hRcc hpath (by rw [← hcell_eq]; exact hcell), fun t ht => by
            rw [hT]; exact hcells_old cc t ht, ?_⟩
        exact h.holder2_token_exists
          (Holder2.cell hRcc hpath (by rw [← hcell_eq]; exact hcell))
      · obtain ⟨path₁, hreach⟩ := hcells' (inst₀, path₀) hcell_eq
        refine Or.inr ⟨?_, ?_⟩
        · intro except hsil o bobj hw' htok hval
          have hunk : T .unknown := by
            rw [hT]
            exact hcell_unknown inst₀ path₁ hreach cc hRcc
          rcases hsil .unknown hunk with hcon | hsil'
          · cases hcon
          · cases hsil'
        · intro except hsil hnotsil o hw' hval hstrong
          have hunk : T .unknown := by
            rw [hT]
            exact hcell_unknown inst₀ path₁ hreach cc hRcc
          rcases hsil .unknown hunk with hcon | hsil'
          · cases hcon
          · cases hsil'
  · intro w T hholder haddrOnly inst path hw
    have horigin : ∃ T₀, Holder p h.R s h.a w T₀ ∧
        ∀ t, T₀ t → T t := by
      cases hholder with
      | env hdefs hok =>
        rename_i y
        have hyx : y ≠ x := by
          intro hcon
          subst hcon
          obtain ⟨cc, hcc⟩ := haddrOnly .unknown hvals_x_unknown
          cases hcc
        rcases hdefs with hdefs | rfl
        · refine ⟨h.a.vals y, ?_, fun t ht => hvals_old y hyx t ht⟩
          simp only [hyx, if_false]
          exact Holder.env hdefs hok
        · exact absurd rfl hyx
      | cell hRcc hpath hcell hload =>
        rename_i cc inst₀ path₀
        have hload_old : LoadableCell p h.R s inst₀ cc := by
          obtain ⟨r, known, hr, hdefs, henv, hRr, hobj⟩ := hload
          have hrx : r ≠ x := by
            intro hcon
            subst hcon
            rw [hop] at hr
            cases hr
          rcases hdefs with hdefs | rfl
          · refine ⟨r, known, hr, hdefs, ?_, hRr, hobj⟩
            simp only [hrx, if_false] at henv
            exact henv
          · exact absurd rfl hrx
        by_cases hcell_eq : cells' (inst₀, path₀) =
            s.cells (inst₀, path₀)
        · exact ⟨h.a.cells cc,
            Holder.cell hRcc hpath (by rw [← hcell_eq]; exact hcell)
              hload_old, fun t ht => hcells_old cc t ht⟩
        · obtain ⟨path₁, hreach⟩ := hcells' (inst₀, path₀) hcell_eq
          obtain ⟨cc', hcc'⟩ := haddrOnly .unknown
            (hcell_unknown inst₀ path₁ hreach cc hRcc)
          cases hcc'
      | frame hf hdefs hok =>
        rename_i f y
        exact ⟨_, Holder.frame hf hdefs hok, fun t ht => ht⟩
      | defer hd hdefs hr =>
        rename_i d y known
        exact ⟨_, Holder.defer hd hdefs hr, fun t ht => ht⟩
      | snap hdefs hm henv hdefs' hr =>
        rename_i m e y env defs known
        have hmx : m ≠ x := by
          intro hcon
          subst hcon
          rw [hop] at hm
          cases hm
        rcases hdefs with hdefs | rfl
        · have henv_old : s.env m = .closure e env defs := by
            simp only [hmx, if_false] at henv
            exact henv
          exact ⟨_, Holder.snap hdefs hm henv_old hdefs' hr,
            fun t ht => ht⟩
        · exact absurd rfl hmx
    obtain ⟨T₀, hholder₀, hsub⟩ := horigin
    have haddr₀ : AddressOnly T₀ :=
      fun t ht => haddrOnly t (hsub t ht)
    obtain ⟨o, path', htok, hval, hread⟩ :=
      h.alpha.2.2.2.1 w T₀ hholder₀ haddr₀ inst path hw
    refine ⟨o, path', hsub _ htok, hval, ?_, ?_⟩
    · intro w' hcell'
      by_cases hcell_eq : cells' (inst, path) = s.cells (inst, path)
      · obtain ⟨t, ht, ha⟩ := hread.1 w'
          (by rw [← hcell_eq]; exact hcell')
        exact ⟨t, ht, hcells_old _ t ha⟩
      · obtain ⟨path₁, hreach⟩ := hcells' (inst, path) hcell_eq
        refine ⟨.unknown, hval_unknown _, hcell_unknown inst path₁ hreach
          ⟨o, path'⟩ ?_⟩
        rw [hw] at hval
        exact hval.1
    · intro hcell'
      by_cases hcell_eq : cells' (inst, path) = s.cells (inst, path)
      · rcases hread.2 (by rw [← hcell_eq]; exact hcell') with ha | ha
        · exact Or.inl (hcells_old _ _ ha)
        · exact Or.inr (hcells_old _ _ ha)
      · obtain ⟨path₁, hreach⟩ := hcells' (inst, path) hcell_eq
        refine Or.inr (hcell_unknown inst path₁ hreach ⟨o, path'⟩ ?_)
        rw [hw] at hval
        exact hval.1
  · intro r known inst hr hdefs henv hRr path path' hpath
    have hrx : r ≠ x := by
      intro hcon
      subst hcon
      rw [hop] at hr
      cases hr
    rcases hdefs with hdefs | rfl
    · simp only [hrx, if_false] at henv
      have hread := h.alpha.2.2.2.2.1 r known inst hr hdefs henv hRr
        path path' hpath
      constructor
      · intro w' hcell'
        by_cases hcell_eq : cells' (inst, path) = s.cells (inst, path)
        · obtain ⟨t, ht, ha⟩ := hread.1 w'
            (by rw [← hcell_eq]; exact hcell')
          exact ⟨t, ht, hcells_old _ t ha⟩
        · obtain ⟨path₁, hreach⟩ := hcells' (inst, path) hcell_eq
          exact ⟨.unknown, hval_unknown _,
            hcell_unknown inst path₁ hreach _ hRr⟩
      · intro hcell'
        by_cases hcell_eq : cells' (inst, path) = s.cells (inst, path)
        · rcases hread.2 (by rw [← hcell_eq]; exact hcell') with
            ha | ha
          · exact Or.inl (hcells_old _ _ ha)
          · exact Or.inr (hcells_old _ _ ha)
        · obtain ⟨path₁, hreach⟩ := hcells' (inst, path) hcell_eq
          exact Or.inr (hcell_unknown inst path₁ hreach _ hRr)
    · exact absurd rfl hrx
  · intro inst path o path' hR hpath w T path₀ hholder hw
    have hread_new : ∀ w', cells' (inst, path) = some w' →
        ∃ t, ValToken p h.R s.iv w' t ∧
          ((abstractStates p (s.blk, s.idx + 1)).cells ⟨o, path'⟩ t ∨
            t = .unknown) := by
      intro w' hcell'
      by_cases hcell_eq : cells' (inst, path) = s.cells (inst, path)
      · exact ⟨.unknown, hval_unknown _, Or.inr rfl⟩
      · obtain ⟨path₁, hreach⟩ := hcells' (inst, path) hcell_eq
        exact ⟨.unknown, hval_unknown _,
          Or.inl (hcell_unknown inst path₁ hreach ⟨o, path'⟩ hR)⟩
    have horigin : (∃ T₀, Holder2 p h.R s h.a w T₀ ∧
        ∀ t, T₀ t → T t) ∨ T .unknown := by
      cases hholder with
      | env hdefs hok =>
        rename_i y
        by_cases hyx : y = x
        · subst hyx
          exact Or.inr hvals_x_unknown
        · rcases hdefs with hdefs | rfl
          · refine Or.inl ⟨h.a.vals y, ?_,
              fun t ht => hvals_old y hyx t ht⟩
            simp only [hyx, if_false]
            exact Holder2.env hdefs hok
          · exact absurd rfl hyx
      | cell hRcc hpathcc hcell =>
        rename_i cc inst₀ path₁
        by_cases hcell_eq : cells' (inst₀, path₁) =
            s.cells (inst₀, path₁)
        · exact Or.inl ⟨h.a.cells cc,
            Holder2.cell hRcc hpathcc
              (by rw [← hcell_eq]; exact hcell),
            fun t ht => hcells_old cc t ht⟩
        · obtain ⟨path₂, hreach⟩ := hcells' (inst₀, path₁) hcell_eq
          exact Or.inr (hcell_unknown inst₀ path₂ hreach cc hRcc)
      | frame hf hdefs hok =>
        rename_i f y
        exact Or.inl ⟨_, Holder2.frame hf hdefs hok, fun t ht => ht⟩
      | defer hd hdefs hr =>
        rename_i d y known
        exact Or.inl ⟨_, Holder2.defer hd hdefs hr, fun t ht => ht⟩
      | snap hdefs hm henv hdefs' hr =>
        rename_i m e y env defs known
        have hmx : m ≠ x := by
          intro hcon
          subst hcon
          rw [hop] at hm
          cases hm
        rcases hdefs with hdefs | rfl
        · have henv_old : s.env m = .closure e env defs := by
            simp only [hmx, if_false] at henv
            exact henv
          exact Or.inl ⟨_, Holder2.snap hdefs hm henv_old hdefs' hr,
            fun t ht => ht⟩
        · exact absurd rfl hmx
    rcases horigin with ⟨T₀, hholder₀, hsub⟩ | hunknown
    · rcases h.alpha.2.2.2.2.2 inst path o path' hR hpath w T₀ path₀
          hholder₀ hw with
        ⟨o', path'', htok, hR₀, hsome, hnone⟩ |
        ⟨hunknown₀, -, -⟩
      · refine Or.inl ⟨o', path'', hsub _ htok, hR₀, ?_, ?_⟩
        · intro w' hcell'
          by_cases hcell_eq : cells' (inst, path) = s.cells (inst, path)
          · obtain ⟨t, ht, ha⟩ := hsome w'
              (by rw [← hcell_eq]; exact hcell')
            exact ⟨t, ht, hcells_old _ t ha⟩
          · obtain ⟨path₁, hreach⟩ := hcells' (inst, path) hcell_eq
            exact ⟨.unknown, hval_unknown _,
              hcell_unknown inst path₁ hreach ⟨o, path'⟩ hR⟩
        · intro hcell'
          by_cases hcell_eq : cells' (inst, path) = s.cells (inst, path)
          · rcases hnone (by rw [← hcell_eq]; exact hcell') with
              ha | ha
            · exact Or.inl (hcells_old _ _ ha)
            · exact Or.inr (hcells_old _ _ ha)
          · obtain ⟨path₁, hreach⟩ := hcells' (inst, path) hcell_eq
            exact Or.inr (hcell_unknown inst path₁ hreach ⟨o, path'⟩ hR)
      · exact Or.inr ⟨hsub _ hunknown₀, hread_new,
          fun _ => Or.inr (Or.inr True.intro)⟩
    · exact Or.inr ⟨hunknown, hread_new,
        fun _ => Or.inr (Or.inr True.intro)⟩
  · intro inst path o path' hR hpath
    by_cases hchanged : cells' (inst, path) ≠ s.cells (inst, path)
    · obtain ⟨path₀, hreach⟩ := hcells' (inst, path) hchanged
      refine ⟨fun w _ => ⟨.unknown, by cases w <;> trivial,
        hcell_unknown inst path₀ hreach ⟨o, path'⟩ hR⟩,
        fun _ => Or.inr (hcell_unknown inst path₀ hreach
          ⟨o, path'⟩ hR)⟩
    · have hcell_eq : cells' (inst, path) = s.cells (inst, path) :=
        Classical.byContradiction (fun hcon => hchanged hcon)
      obtain ⟨hsome, hnone⟩ := h.alphaCellsToken inst path o path'
        hR hpath
      refine ⟨fun w hw => ?_, fun hw => ?_⟩
      · dsimp only [] at hw
        rw [hcell_eq] at hw
        obtain ⟨t, ht, ha⟩ := hsome w hw
        exact ⟨t, ht, hcells_old _ t ha⟩
      · dsimp only [] at hw
        rw [hcell_eq] at hw
        rcases hnone hw with ha | ha
        · exact Or.inl (hcells_old _ _ ha)
        · exact Or.inr (hcells_old _ _ ha)
  · exact h.execBefore_seqExec rfl rfl rfl
  · intro y inst hR
    obtain ⟨pt, hpt, hy⟩ := h.allocExec y inst hR
    exact ⟨pt, Or.inl hpt, hy⟩
  · intro y inst hlatest
    exact h.latestRel y inst hlatest
  · intro r y hchain hstrong hdefs o henv
    obtain ⟨ei, recv, fresh, hcall⟩ := chainOrigin_call hchain
    have hrx : r ≠ x := by
      intro hcon
      subst hcon
      rw [hop] at hcall
      cases hcall
    rcases hdefs with hdefs | rfl
    · apply h.chainLatest r y hchain hstrong hdefs o
      simp only [hrx, if_false] at henv
      exact henv
    · exact absurd rfl hrx
  · intro w T' except o hholder _ _ _ _ _ hexc
    obtain ⟨y, rfl, hlatest, hepoch⟩ := hexc
    refine Or.inr ⟨y, rfl, hlatest, fun e he => ?_⟩
    obtain ⟨hinst, halloc, -⟩ := hepoch e he
    exact ⟨hinst, halloc, hholder.place⟩
  · intro w T' except o hholder _ _ _ _ _ hexc
    obtain ⟨y, rfl, hlatest, hepoch⟩ := hexc
    refine Or.inr ⟨y, rfl, hlatest, fun e he => ?_⟩
    obtain ⟨hinst, halloc, -⟩ := hepoch e he
    exact ⟨hinst, halloc, hholder.place⟩

/-- Entering a closure body transports: the snapshot's roots are
the environment, the caller is the new frame, and the entry state
joins the state the body is entered from.  The caller frame's
values, persistence, and holder readings are the step's own: a
call joins the call point into the return point, an escaping or
deferred body is entered from a return whose tokens are read on
the return point alone. -/
theorem Inv.step_entry {p : Prog} (hwf : p.wf = true)
    (hshape : Shape p) {s : CState} (h : Inv p s)
    {e m : Nat} {env : Nat → CVal} {defs : Nat → Prop}
    {f : CFrame} {defersNew : List (Nat × (Nat → CVal) ×
      (Nat → Prop))}
    (he : e ∈ closureEntries p)
    (hdefs_m : s.defs m)
    (hm : p.ops[m]? = some (Op.mkClosure e))
    (henv_m : s.env m = .closure e env defs)
    (hf_blk : f.blk = s.blk) (hf_env : f.env = s.env)
    (hf_defs : f.defs = s.defs) (hf_origin : f.origin.entry = e)
    (hcomponent : h.a.le (abstractStates p (e, 0)))
    (hdefer_origin : ∀ d ∈ defersNew, d ∈ s.defers)
    (hframeVals_caller : f.blk < p.blocks.length ∧
      f.idx ≤ (instrsOf p f.blk).length ∧
      (∀ o, ∃ q, (abstractStates p (f.blk, f.idx)).prov o q) ∧
      (∀ v, f.defs v →
        (∃ t, ValToken p h.R s.iv (f.env v) t ∧
          (abstractStates p (f.blk, f.idx)).vals v t) ∧
        (abstractStates p (f.blk, f.idx)).defs v ∧
        operandOK p f.blk v ∧
        (∀ b k, p.ops[v]? ≠ some (.fieldAddr b k)) ∧
        (∀ b ix, p.ops[v]? ≠ some (.indexAddr b ix))) ∧
      (∀ m' e', p.ops[m']? = some (Op.mkClosure e') → f.defs m' →
        ∃ env' defs', f.env m' = .closure e' env' defs' ∧
          ∀ v, defs' v → capturedBy p e' v = true ∧ f.defs v ∧
            ∃ known inst, p.ops[v]? = some (.root known) ∧
              env' v = .addr inst [] ∧
              h.R inst (rootObj v known)) ∧
      (∀ v, f.defs v → DefsOrigin p f.blk v))
    (hframePersist_caller : ∀ v, f.defs v →
      (abstractStates p (e, 0)).defs v ∧
      ∀ t, (abstractStates p (f.blk, f.idx)).vals v t →
        (abstractStates p (e, 0)).vals v t)
    (hframeOriginValid_caller : FrameOriginValid p f)
    (hstack_caller : ∀ g rest, s.frames = g :: rest →
      f.blk ∈ bodyBlocks p g.origin.entry)
    (hexec_caller : ∀ pt, h.ghost.exec pt →
      p.afterPt pt s.blk s.idx = true →
      p.afterPt pt f.blk f.idx = true)
    (hframe_holder : ∀ v, f.defs v → operandOK p f.blk v →
      ((∃ T, Holder p h.R s h.a (f.env v) T ∧
        (∀ t, T t → (abstractStates p (f.blk, f.idx)).vals v t) ∧
        ∃ tok, T tok ∧ ValToken p h.R s.iv (f.env v) tok) ∨
        HolderDirect p h.R ({ s with
          blk := e, idx := 0, prev := s.blk,
          frames := (f :: s.frames), defers := defersNew,
          env := env, defs := defs } : CState)
          (abstractStates p (e, 0))
          ({ h.ghost with
        epoch := fun e' =>
            if e' = e then h.ghost.epoch e + 1
            else h.ghost.epoch e' } : Ghost) (f.env v)
          ((abstractStates p (f.blk, f.idx)).vals v)) ∧
      (AddressOnly ((abstractStates p (f.blk, f.idx)).vals v) →
        ∀ inst path, f.env v = .addr inst path →
        ∃ o path',
          (abstractStates p (f.blk, f.idx)).vals v
            (.addr ⟨o, path'⟩) ∧
          ValToken p h.R s.iv (f.env v) (.addr ⟨o, path'⟩) ∧
          (∀ w, s.cells (inst, path) = some w →
            ∃ t, ValToken p h.R s.iv w t ∧
              (abstractStates p (e, 0)).cells ⟨o, path'⟩ t) ∧
          (s.cells (inst, path) = none →
            (abstractStates p (e, 0)).cells ⟨o, path'⟩ .nil ∨
            (abstractStates p (e, 0)).cells ⟨o, path'⟩
              .unknown)) ∧
      ((∀ inst path o path', h.R inst o →
        PathCorr s.iv path path' →
        ∀ path₀, f.env v = .addr inst path₀ →
        (∃ o' path'',
          (abstractStates p (f.blk, f.idx)).vals v
            (.addr ⟨o', path''⟩) ∧ h.R inst o' ∧
          (∀ w, s.cells (inst, path) = some w →
            ∃ t, ValToken p h.R s.iv w t ∧
              (abstractStates p (e, 0)).cells ⟨o, path'⟩ t) ∧
          (s.cells (inst, path) = none →
            (abstractStates p (e, 0)).cells ⟨o, path'⟩ .nil ∨
            (abstractStates p (e, 0)).cells ⟨o, path'⟩
              .unknown)) ∨
        ((abstractStates p (f.blk, f.idx)).vals v .unknown ∧
          (∀ w, s.cells (inst, path) = some w →
            ∃ t, ValToken p h.R s.iv w t ∧
              ((abstractStates p (e, 0)).cells ⟨o, path'⟩ t ∨
                t = .unknown)) ∧
          (s.cells (inst, path) = none →
            (abstractStates p (e, 0)).cells ⟨o, path'⟩ .nil ∨
            (abstractStates p (e, 0)).cells ⟨o, path'⟩ .unknown ∨
            True)))) ∧
      ((∃ T, Holder2 p h.R s h.a (f.env v) T ∧
        (∀ t, T t → (abstractStates p (f.blk, f.idx)).vals v t) ∧
        ∃ tok, T tok ∧ ValToken p h.R s.iv (f.env v) tok) ∨
        HolderDirect p h.R ({ s with
          blk := e, idx := 0, prev := s.blk,
          frames := (f :: s.frames), defers := defersNew,
          env := env, defs := defs } : CState)
          (abstractStates p (e, 0))
          ({ h.ghost with
        epoch := fun e' =>
            if e' = e then h.ghost.epoch e + 1
            else h.ghost.epoch e' } : Ghost) (f.env v)
          ((abstractStates p (f.blk, f.idx)).vals v))) :
    ∃ h' : Inv p { s with
        blk := e, idx := 0, prev := s.blk,
        frames := (f :: s.frames), defers := defersNew,
        env := env, defs := defs },
      h'.R = h.R ∧
      h'.ghost = { h.ghost with
        epoch := fun e' =>
        if e' = e then h.ghost.epoch e + 1
        else h.ghost.epoch e' } ∧
      h'.a = abstractStates p (e, 0) := by
  obtain ⟨env', defs', henv', hsnap⟩ := h.snapShape m e hm hdefs_m
  rw [henv_m] at henv'
  cases henv'
  have hclo_e : p.cloOf e = true := closureEntries_clo hwf he
  have hblk_e : e < p.blocks.length := by
    unfold Prog.cloOf at hclo_e
    cases hb : p.blocks[e]? with
    | none => simp [hb] at hclo_e
    | some blk => exact (List.getElem?_eq_some_iff.1 hb).1
  have hle_prov : ∀ o q, h.a.prov o q →
      (abstractStates p (e, 0)).prov o q :=
    fun o q hq => hcomponent.2.2.1 o q hq
  have hprovAll : ∀ o, ∃ q, (abstractStates p (e, 0)).prov o q := by
    intro o
    obtain ⟨q, hq⟩ := h.provAll o
    exact ⟨q, hle_prov o q hq⟩
  have hprov : ∀ w T, Holder p h.R s h.a w T → ∀ except,
      SilentExcept (abstractStates p (e, 0)) T except →
      ∀ o, T (.obj o) → ∃ q, h.a.prov o q :=
    fun w T hholder except hsil o htok =>
      h.provTokens w T hholder _
        (Or.inr (Or.inl ⟨except, hsil⟩)) o htok
  have hsnap_root : ∀ v, defs v → s.defs v ∧
      ∃ known inst, p.ops[v]? = some (.root known) ∧
        env v = .addr inst [] ∧ h.R inst (rootObj v known) := by
    intro v hv
    obtain ⟨-, hvdefs, known, inst, hr, henv, hR⟩ := hsnap v hv
    exact ⟨hvdefs, known, inst, hr, henv, hR⟩
  have hdefs_entry_root : ∀ v, defs v →
      (abstractStates p (e, 0)).defs v := by
    intro v hv
    obtain ⟨hvdefs, known, inst, hr, henv, -⟩ := hsnap_root v hv
    exact hcomponent.2.2.2.2 v
      (h.rootHolderDefs v known hr ⟨inst, Or.inr (Or.inr (Or.inr
        ⟨m, e, env, defs, hdefs_m, hm, henv_m, hv, henv⟩))⟩)
  have hrootHolderDefs' : ∀ r known, p.ops[r]? = some (.root known) →
      (∃ inst, (defs r ∧ env r = .addr inst []) ∨
        (∃ g ∈ f :: s.frames, g.defs r ∧ g.env r = .addr inst []) ∨
        (∃ d ∈ defersNew, d.2.2 r ∧ d.2.1 r = .addr inst []) ∨
        (∃ m' e' env' defs', defs m' ∧
          p.ops[m']? = some (Op.mkClosure e') ∧
          env m' = .closure e' env' defs' ∧ defs' r ∧
          env' r = .addr inst [])) →
      (abstractStates p (e, 0)).defs r := by
    intro r known hr hsource
    apply hcomponent.2.2.2.2
    apply h.rootHolderDefs r known hr
    rcases hsource with ⟨inst, hsrc | hsrc | hsrc |
      ⟨m', e', env', defs', hsrc⟩⟩
    · obtain ⟨hdefs, henv⟩ := hsrc
      exact ⟨inst, Or.inr (Or.inr (Or.inr
        ⟨m, e, env, defs, hdefs_m, hm, henv_m, hdefs, henv⟩))⟩
    · obtain ⟨g, hg, hdefs, henv⟩ := hsrc
      rcases List.mem_cons.1 hg with rfl | hg
      · exact ⟨inst, Or.inl ⟨hf_defs ▸ hdefs, hf_env ▸ henv⟩⟩
      · exact ⟨inst, Or.inr (Or.inl ⟨g, hg, hdefs, henv⟩)⟩
    · obtain ⟨d, hd, hdefs, henv⟩ := hsrc
      exact ⟨inst, Or.inr (Or.inr (Or.inl
        ⟨d, hdefer_origin d hd, hdefs, henv⟩))⟩
    · obtain ⟨hdefs, hm', henv, hdefs', henv'⟩ := hsrc
      obtain ⟨-, -, known', -, hr', -⟩ := hsnap m' hdefs
      rw [hr'] at hm'
      cases hm'
  have hframePersist' : ∀ g ∈ f :: s.frames, ∀ v, g.defs v →
      (abstractStates p (e, 0)).defs v ∧
      ∀ t, (abstractStates p (g.blk, g.idx)).vals v t →
        (abstractStates p (e, 0)).vals v t := by
    intro g hg v hv
    rcases List.mem_cons.1 hg with rfl | hg
    · exact hframePersist_caller v hv
    · obtain ⟨hdefs, hvals⟩ := h.framePersist g hg v hv
      exact ⟨hcomponent.2.2.2.2 v hdefs,
        fun t ht => hcomponent.1 v t (hvals t ht)⟩
  have hsnapShape' : ∀ m' e', p.ops[m']? = some (Op.mkClosure e') →
      defs m' → ∃ env' defs', env m' = .closure e' env' defs' ∧
        ∀ v, defs' v → capturedBy p e' v = true ∧ defs v ∧
          ∃ known inst, p.ops[v]? = some (.root known) ∧
            env' v = .addr inst [] ∧ h.R inst (rootObj v known) := by
    intro m' e' hm' hdefs
    obtain ⟨-, -, known, -, hr, -⟩ := hsnap m' hdefs
    rw [hr] at hm'
    cases hm'
  have hdeferShape' : ∀ d ∈ defersNew, ∃ m' : Nat,
      p.ops[m']? = some (Op.mkClosure d.1) ∧
      (∃ b i x : Nat, (instrsOf p b)[i]? = some x ∧
        p.ops[x]? = some (Op.deferFn d.1)) ∧
      ∀ v, d.2.2 v → capturedBy p d.1 v = true ∧
        ∃ known inst, p.ops[v]? = some (.root known) ∧
          d.2.1 v = .addr inst [] ∧ h.R inst (rootObj v known) :=
    fun d hd => h.deferShape d (hdefer_origin d hd)
  have hreach : ∀ w T,
      Holder p h.R { s with
        blk := e, idx := 0, prev := s.blk,
        frames := (f :: s.frames), defers := defersNew,
        env := env, defs := defs } (abstractStates p (e, 0)) w T →
      ∀ t, T t → HolderReachTok p (abstractStates p (e, 0)) T t :=
    fun w T hholder t ht =>
      holderReachTok_of_fields hwf
        (closed_abstractStates p _) hdefs_entry_root hsnapShape'
        hdeferShape' hframePersist' hrootHolderDefs' hholder ht
  have hroot_token : ∀ v, defs v →
      ∃ known inst, p.ops[v]? = some (.root known) ∧
        env v = .addr inst [] ∧ h.R inst (rootObj v known) ∧
        (abstractStates p (e, 0)).vals v
          (.addr ⟨rootObj v known, []⟩) := by
    intro v hv
    obtain ⟨-, known, inst, hr, henv, hR⟩ := hsnap_root v hv
    refine ⟨known, inst, hr, henv, hR, ?_⟩
    apply (closed_abstractStates p (e, 0)).1
    show derivedVals p (abstractStates p (e, 0)) v _
    unfold derivedVals rootObj
    cases known <;> simp [hr]
  refine h.transport_R (R' := h.R)
    (ghost' := { h.ghost with
        epoch := fun e' =>
      if e' = e then h.ghost.epoch e + 1 else h.ghost.epoch e' })
    (a' := abstractStates p (e, 0))
    (s' := { s with
        blk := e, idx := 0, prev := s.blk,
        frames := (f :: s.frames), defers := defersNew,
        env := env, defs := defs })
    hle_prov h.aliasComplete h.unknownUnique h.unknownOrigin
    h.siteOrigin h.strongStoreUnique ?_ ?_ ?_ ?_ rfl
    (Or.inl rfl) (Or.inl (AState.le_refl _))
    (closed_abstractStates p _) ⟨hblk_e, Nat.zero_le _⟩
    ?_ ?_ ?_ ?_ hsnapShape' hdeferShape' ?_ hframePersist'
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hprovAll ?_ ?_ hrootHolderDefs'
    ?_ ?_ hdefs_entry_root ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_

  · intro w T T' except o bobj hholder' hholder hsub htokexists
      hsil hw htok hval
    exact h.holderFine_of_le hle_prov hprov hholder hsub
      htokexists hsil hw htok hval
  · intro w T T' except o hholder' hholder hsub htokexists hsil
      hnotsil hw hval hstrong
    rcases h.exceptionLatest_of_le hle_prov hprov hholder hsub
        htokexists hsil hnotsil hw hval hstrong with
      hfine | hexc | hunk | hprov_unknown
    · exact Or.inl hfine
    · obtain ⟨x, rfl, hlatest, hepoch⟩ := hexc
      refine Or.inr (Or.inl ⟨x, rfl, hlatest, fun e' he' => ?_⟩)
      obtain ⟨hinst, halloc, -⟩ := hepoch e' he'
      refine ⟨hinst, ?_, hholder'.place⟩
      by_cases hee : e' = e
      · show h.ghost.allocEpoch x ≤
          (if e' = e then h.ghost.epoch e + 1
            else h.ghost.epoch e')
        rw [if_pos hee, ← hee]
        omega
      · show h.ghost.allocEpoch x ≤
          (if e' = e then h.ghost.epoch e + 1
            else h.ghost.epoch e')
        rw [if_neg hee]
        exact halloc
    · exact Or.inr (Or.inr (Or.inl hunk))
    · exact Or.inr (Or.inr (Or.inr hprov_unknown))
  · intro w T T' except o bobj hholder' hholder hsub htokexists
      hsil hw htok hval
    exact h.holderFine2_of_le hle_prov (fun w T _ except _ o _ => h.provAll o) hholder hsub
      htokexists hsil hw htok hval
  · intro w T T' except o hholder' hholder hsub htokexists hsil
      hnotsil hw hval hstrong
    rcases h.exceptionLatest2_of_le hle_prov (fun w T _ except _ o _ => h.provAll o) hholder hsub
        htokexists hsil hnotsil hw hval hstrong with
      hfine | hexc | hunk | hprov_unknown
    · exact Or.inl hfine
    · obtain ⟨x, rfl, hlatest, hepoch⟩ := hexc
      refine Or.inr (Or.inl ⟨x, rfl, hlatest, fun e' he' => ?_⟩)
      obtain ⟨hinst, halloc, -⟩ := hepoch e' he'
      refine ⟨hinst, ?_, hholder'.place⟩
      by_cases hee : e' = e
      · show h.ghost.allocEpoch x ≤
          (if e' = e then h.ghost.epoch e + 1
            else h.ghost.epoch e')
        rw [if_pos hee, ← hee]
        omega
      · show h.ghost.allocEpoch x ≤
          (if e' = e then h.ghost.epoch e + 1
            else h.ghost.epoch e')
        rw [if_neg hee]
        exact halloc
    · exact Or.inr (Or.inr (Or.inl hunk))
    · exact Or.inr (Or.inr (Or.inr hprov_unknown))
  · intro r known inst hr hdefs henv
    obtain ⟨-, known', inst', hr', henv', hR⟩ := hsnap_root r hdefs
    rw [hr] at hr'
    cases hr'
    dsimp only [] at henv
    rw [henv'] at henv
    cases henv
    exact hR
  · intro v hv
    obtain ⟨-, known, -, hr, -, -⟩ := hsnap_root v hv
    exact operandOK_derived (by
      unfold isDerivedOp
      rw [hr]
      exact True.intro)
  · intro v hv
    obtain ⟨-, known, -, hr, -, -⟩ := hsnap_root v hv
    constructor <;> intro b k hop <;> rw [hr] at hop <;> cases hop
  · intro v hv
    obtain ⟨-, known, -, hr, -, -⟩ := hsnap_root v hv
    exact Or.inl ⟨known, hr⟩
  · intro g hg
    rcases List.mem_cons.1 hg with rfl | hg
    · exact hframeVals_caller
    · exact h.frameVals g hg
  · intro g hg
    rcases List.mem_cons.1 hg with rfl | hg
    · exact hframeOriginValid_caller
    · exact h.frameOriginValid g hg
  · intro g rest hg
    cases hg
    dsimp only []
    rw [hf_origin]
    exact entry_mem_bodyBlocks hwf he
  · intro g₁ g₂ rest hg
    dsimp only [] at hg
    injection hg with h1 h2
    subst h1
    rcases hframes_eq : s.frames with _ | ⟨g, rest'⟩
    · rw [hframes_eq] at h2
      cases h2
    · rw [hframes_eq] at h2
      injection h2 with h3 h4
      subst h3
      exact hstack_caller g rest' hframes_eq
  · intro pt hpt
    exact Before.frame_push rfl
      (fun hafter => hexec_caller pt hpt hafter)
      (h.execBefore pt hpt)
  · intro x inst hR
    exact h.allocExec x inst hR
  · intro x inst hlatest
    exact h.latestRel x inst hlatest
  · intro r x hchain _ hdefs
    obtain ⟨-, known, -, hr, -, -⟩ := hsnap_root r hdefs
    obtain ⟨ei, recv, fresh, hcall⟩ := chainOrigin_call hchain
    rw [hr] at hcall
    cases hcall
  · intro hframes
    cases hframes
  · intro g hframes
    dsimp only [] at hframes
    rcases hframes_eq : s.frames with _ | ⟨g', rest⟩
    · rw [hframes_eq] at hframes
      cases hframes
      rw [hf_blk]
      exact h.funcRegion hframes_eq
    · rw [hframes_eq] at hframes
      cases hframes
  · intro w T' hholder'
    refine ⟨?_, fun _ _ => hreach w T' hholder',
      fun _ _ o _ => hprovAll o,
      fun o bobj _ _ _ => hprovAll bobj⟩
    cases hholder' with
    | env hdefs hok =>
      obtain ⟨hvdefs, known, inst, hr, henv, hR⟩ :=
        hsnap_root _ hdefs
      refine Or.inr ⟨?_, ?_⟩
      · intro except hsil o bobj hw htok hval
        have hw2 : env _ = .obj o := hw
        rw [henv] at hw2
        cases hw2
      · intro except hsil hnotsil o hw hval hstrong
        have hw2 : env _ = .obj o := hw
        rw [henv] at hw2
        cases hw2
    | cell hR hpath hcell hload =>
      rename_i cc inst path
      refine Or.inr ⟨?_, ?_⟩
      · intro except hsil o bobj hw htok hval
        exact h.holderFine2_of_le hle_prov
          (fun w T _ except _ o _ => h.provAll o)
          (Holder2.cell hR hpath hcell)
          (fun t ht => hcomponent.2.1 cc t ht)
          (h.holder2_token_exists (Holder2.cell hR hpath hcell))
          hsil hw htok hval
      · intro except hsil hnotsil o hw hval hstrong
        rcases h.exceptionLatest2_of_le hle_prov
            (fun w T _ except _ o _ => h.provAll o)
            (Holder2.cell hR hpath hcell)
            (fun t ht => hcomponent.2.1 cc t ht)
            (h.holder2_token_exists (Holder2.cell hR hpath hcell))
            hsil hnotsil hw hval hstrong with
          hfine | ⟨x, rfl, hlatest, hepoch⟩ | hunk | hprovunk
        · exact Or.inl hfine
        · refine Or.inr (Or.inl ⟨x, rfl, hlatest, fun e' he' => ?_⟩)
          obtain ⟨hinst, halloc, -⟩ := hepoch e' he'
          refine ⟨hinst, ?_, Or.inr (Or.inl ⟨inst, path, hcell⟩)⟩
          dsimp only []
          by_cases hee : e' = e
          · rw [if_pos hee, ← hee]
            omega
          · rw [if_neg hee]
            exact halloc
        · exact Or.inr (Or.inr (Or.inl hunk))
        · exact Or.inr (Or.inr (Or.inr hprovunk))
    | frame hf hdefs hok =>
      rename_i g v
      rcases List.mem_cons.1 hf with rfl | hf
      · exact (hframe_holder v hdefs hok).1
      · exact Or.inl ⟨_, Holder.frame hf hdefs hok,
          fun t ht => ht,
          h.holder_token_exists (Holder.frame hf hdefs hok)⟩
    | defer hd hdefs hr =>
      exact Or.inl ⟨_, Holder.defer (hdefer_origin _ hd) hdefs hr,
        fun t ht => ht,
        h.holder_token_exists
          (Holder.defer (hdefer_origin _ hd) hdefs hr)⟩
    | snap hdefs hm' henv hdefs' hr =>
      obtain ⟨-, known, -, hr', -, -⟩ := hsnap_root _ hdefs
      rw [hr'] at hm'
      cases hm'
  · intro v hv
    obtain ⟨known, inst, hr, henv, hR, htok⟩ := hroot_token v hv
    refine ⟨.addr ⟨rootObj v known, []⟩, ?_, htok⟩
    dsimp only []
    rw [henv]
    exact ⟨hR, PathCorr.nil⟩
  · intro w T hholder haddrOnly inst path hw
    cases hholder with
    | env hdefs hok =>
      obtain ⟨known, inst', hr, henv, hR, htok⟩ :=
        hroot_token _ hdefs
      dsimp only [] at hw
      rw [henv] at hw
      cases hw
      refine ⟨rootObj _ known, [], htok, ?_, ?_⟩
      · dsimp only []
        rw [henv]
        exact ⟨hR, PathCorr.nil⟩
      obtain ⟨hread, hnone⟩ := h.alphaCellsToken inst [] (rootObj _ known)
          [] hR PathCorr.nil
      refine ⟨fun w hw' => ?_, fun hnone' => ?_⟩
      · obtain ⟨t, ht, ha⟩ := hread w hw'
        exact ⟨t, ht, hcomponent.2.1 _ t ha⟩
      · rcases hnone hnone' with hnil | hunk
        · exact Or.inl (hcomponent.2.1 _ _ hnil)
        · exact Or.inr (hcomponent.2.1 _ _ hunk)
    | cell hR hpath hcell hload =>
      rename_i cc inst₁ path₁
      obtain ⟨tok, htok, hval⟩ :=
        h.holder2_token_exists (Holder2.cell hR hpath hcell)
      obtain ⟨c, rfl⟩ := haddrOnly tok (hcomponent.2.1 cc tok htok)
      obtain ⟨hread, hnone⟩ := h.alphaCellsToken inst path c.obj
        c.path (by rw [hw] at hval; exact hval.1)
        (by rw [hw] at hval; exact hval.2)
      refine ⟨c.obj, c.path, hcomponent.2.1 cc _ htok, hval, ?_, ?_⟩
      · intro w hw'
        obtain ⟨t, ht, ha⟩ := hread w hw'
        exact ⟨t, ht, hcomponent.2.1 _ t ha⟩
      · intro hnone'
        rcases hnone hnone' with hnil | hunk'
        · exact Or.inl (hcomponent.2.1 _ _ hnil)
        · exact Or.inr (hcomponent.2.1 _ _ hunk')
    | frame hf hdefs hok =>
      rename_i g v
      rcases List.mem_cons.1 hf with rfl | hf
      · exact (hframe_holder v hdefs hok).2.1 haddrOnly inst
          path hw
      · obtain ⟨o, path', htok, hval, hread, hnone⟩ :=
          h.alpha.2.2.2.1 _ _ (Holder.frame hf hdefs hok)
            haddrOnly inst path hw
        refine ⟨o, path', htok, hval, ?_, ?_⟩
        · intro w hw'
          obtain ⟨t, ht, ha⟩ := hread w hw'
          exact ⟨t, ht, hcomponent.2.1 _ t ha⟩
        · intro hnone'
          rcases hnone hnone' with hnil | hunk
          · exact Or.inl (hcomponent.2.1 _ _ hnil)
          · exact Or.inr (hcomponent.2.1 _ _ hunk)
    | defer hd hdefs hr =>
      obtain ⟨o, path', htok, hval, hread, hnone⟩ :=
        h.alpha.2.2.2.1 _ _
          (Holder.defer (hdefer_origin _ hd) hdefs hr)
          haddrOnly inst path hw
      refine ⟨o, path', htok, hval, ?_, ?_⟩
      · intro w hw'
        obtain ⟨t, ht, ha⟩ := hread w hw'
        exact ⟨t, ht, hcomponent.2.1 _ t ha⟩
      · intro hnone'
        rcases hnone hnone' with hnil | hunk
        · exact Or.inl (hcomponent.2.1 _ _ hnil)
        · exact Or.inr (hcomponent.2.1 _ _ hunk)
    | snap hdefs hm' henv hdefs' hr =>
      obtain ⟨-, known, -, hr', -, -⟩ := hsnap_root _ hdefs
      rw [hr'] at hm'
      cases hm'
  · intro r known inst hr hdefs henv hR path path' hpath
    obtain ⟨hread, hnone⟩ := h.alphaCellsToken inst path (rootObj r known) path'
      hR hpath
    refine ⟨fun w hw => ?_, fun hnone' => ?_⟩
    · obtain ⟨t, ht, ha⟩ := hread w hw
      exact ⟨t, ht, hcomponent.2.1 _ t ha⟩
    · rcases hnone hnone' with hnil | hunk
      · exact Or.inl (hcomponent.2.1 _ _ hnil)
      · exact Or.inr (hcomponent.2.1 _ _ hunk)
  · intro inst path o path' hR hpath w T path₀ hholder hw
    cases hholder with
    | env hdefs hok =>
      obtain ⟨hvdefs, known, inst', hr, henv, hR'⟩ :=
        hsnap_root _ hdefs
      obtain ⟨known, inst', hr, henv, hRroot, htok⟩ := hroot_token _ hdefs
      dsimp only [] at hw
      rw [henv] at hw
      cases hw
      obtain ⟨hread, hnone⟩ := h.alphaCellsToken inst path o path'
        hR hpath
      refine Or.inl ⟨rootObj _ known, [], htok, hRroot, ?_, ?_⟩
      · intro w hw'
        obtain ⟨t, ht, ha⟩ := hread w hw'
        exact ⟨t, ht, hcomponent.2.1 _ t ha⟩
      · intro hnone'
        rcases hnone hnone' with hnil | hunk'
        · exact Or.inl (hcomponent.2.1 _ _ hnil)
        · exact Or.inr (hcomponent.2.1 _ _ hunk')
    | cell hR' hpath' hcell =>
      rename_i cc inst₁ path₁
      obtain ⟨o', path'', htok, hR'', hread, hnone⟩ | hunk :=
        h.alpha.2.2.2.2.2 inst path o path' hR hpath _
          (h.a.cells cc) path₀ (Holder2.cell hR' hpath' hcell) hw
      · refine Or.inl ⟨o', path'', hcomponent.2.1 cc _ htok,
          hR'', ?_, ?_⟩
        · intro w hw'
          obtain ⟨t, ht, ha⟩ := hread w hw'
          exact ⟨t, ht, hcomponent.2.1 _ t ha⟩
        · intro hnone'
          rcases hnone hnone' with hnil | hunk'
          · exact Or.inl (hcomponent.2.1 _ _ hnil)
          · exact Or.inr (hcomponent.2.1 _ _ hunk')
      · obtain ⟨hunk_tok, hread, hnone⟩ := hunk
        refine Or.inr ⟨hcomponent.2.1 cc _ hunk_tok, ?_, ?_⟩
        · intro w hw'
          obtain ⟨t, ht, ha⟩ := hread w hw'
          rcases ha with ha | rfl
          · exact ⟨t, ht, Or.inl (hcomponent.2.1 _ t ha)⟩
          · exact ⟨.unknown, ht, Or.inr rfl⟩
        · intro hnone'
          rcases hnone hnone' with hnil | hunk' | -
          · exact Or.inl (hcomponent.2.1 _ _ hnil)
          · exact Or.inr (Or.inl (hcomponent.2.1 _ _ hunk'))
          · exact Or.inr (Or.inr True.intro)
    | frame hf hdefs hok =>
      rename_i g v
      rcases List.mem_cons.1 hf with rfl | hf
      · exact (hframe_holder v hdefs hok).2.2.1 inst path o path'
          hR hpath path₀ hw
      · obtain ⟨o', path'', htok, hR', hread, hnone⟩ | hunk :=
          h.alpha.2.2.2.2.2 inst path o path' hR hpath _ _ path₀
            (Holder2.frame hf hdefs hok) hw
        · refine Or.inl ⟨o', path'', htok, hR', ?_, ?_⟩
          · intro w hw'
            obtain ⟨t, ht, ha⟩ := hread w hw'
            exact ⟨t, ht, hcomponent.2.1 _ t ha⟩
          · intro hnone'
            rcases hnone hnone' with hnil | hunk'
            · exact Or.inl (hcomponent.2.1 _ _ hnil)
            · exact Or.inr (hcomponent.2.1 _ _ hunk')
        · obtain ⟨hunk_tok, hread, hnone⟩ := hunk
          refine Or.inr ⟨hunk_tok, ?_, ?_⟩
          · intro w hw'
            obtain ⟨t, ht, ha⟩ := hread w hw'
            rcases ha with ha | rfl
            · exact ⟨t, ht, Or.inl (hcomponent.2.1 _ t ha)⟩
            · exact ⟨.unknown, ht, Or.inr rfl⟩
          · intro hnone'
            rcases hnone hnone' with hnil | hunk' | -
            · exact Or.inl (hcomponent.2.1 _ _ hnil)
            · exact Or.inr (Or.inl (hcomponent.2.1 _ _ hunk'))
            · exact Or.inr (Or.inr True.intro)
    | defer hd hdefs hr =>
      obtain ⟨o', path'', htok, hR', hread, hnone⟩ | hunk :=
        h.alpha.2.2.2.2.2 inst path o path' hR hpath _ _ path₀
          (Holder2.defer (hdefer_origin _ hd) hdefs hr) hw
      · refine Or.inl ⟨o', path'', htok, hR', ?_, ?_⟩
        · intro w hw'
          obtain ⟨t, ht, ha⟩ := hread w hw'
          exact ⟨t, ht, hcomponent.2.1 _ t ha⟩
        · intro hnone'
          rcases hnone hnone' with hnil | hunk'
          · exact Or.inl (hcomponent.2.1 _ _ hnil)
          · exact Or.inr (hcomponent.2.1 _ _ hunk')
      · obtain ⟨hunk_tok, hread, hnone⟩ := hunk
        refine Or.inr ⟨hunk_tok, ?_, ?_⟩
        · intro w hw'
          obtain ⟨t, ht, ha⟩ := hread w hw'
          rcases ha with ha | rfl
          · exact ⟨t, ht, Or.inl (hcomponent.2.1 _ t ha)⟩
          · exact ⟨.unknown, ht, Or.inr rfl⟩
        · intro hnone'
          rcases hnone hnone' with hnil | hunk' | -
          · exact Or.inl (hcomponent.2.1 _ _ hnil)
          · exact Or.inr (Or.inl (hcomponent.2.1 _ _ hunk'))
          · exact Or.inr (Or.inr True.intro)
    | snap hdefs hm' henv hdefs' hr =>
      obtain ⟨-, known, -, hr', -, -⟩ := hsnap_root _ hdefs
      rw [hr'] at hm'
      cases hm'
  · intro w T hholder a₁ hkind
    constructor
    · intro v _ _ _ o _
      exact hprovAll o
    · intro c inst path _ _ _ _ o _
      exact hprovAll o
  · intro hjoin
    cases hjoin.2.2.1
  · intro hjoin
    cases hjoin.2.2.1
  · intro hjoin
    cases hjoin.2.2.1
  · intro w T' hholder'
    cases hholder' with
    | env hdefs hok =>
      obtain ⟨hvdefs, known, inst, hr, henv, hR⟩ :=
        hsnap_root _ hdefs
      refine Or.inr ⟨?_, ?_⟩
      · intro except hsil o bobj hw htok hval
        have hw2 : env _ = .obj o := hw
        rw [henv] at hw2
        cases hw2
      · intro except hsil hnotsil o hw hval hstrong
        have hw2 : env _ = .obj o := hw
        rw [henv] at hw2
        cases hw2
    | cell hR hpath hcell =>
      rename_i cc inst path
      exact Or.inl ⟨h.a.cells cc, Holder2.cell hR hpath hcell,
        fun t ht => hcomponent.2.1 cc t ht,
        h.holder2_token_exists (Holder2.cell hR hpath hcell)⟩
    | frame hf hdefs hok =>
      rename_i g v
      rcases List.mem_cons.1 hf with rfl | hf
      · exact (hframe_holder v hdefs hok).2.2.2
      · exact Or.inl ⟨_, Holder2.frame hf hdefs hok,
          fun t ht => ht,
          h.holder2_token_exists (Holder2.frame hf hdefs hok)⟩
    | defer hd hdefs hr =>
      exact Or.inl ⟨_, Holder2.defer (hdefer_origin _ hd) hdefs hr,
        fun t ht => ht,
        h.holder2_token_exists
          (Holder2.defer (hdefer_origin _ hd) hdefs hr)⟩
    | snap hdefs hm' henv hdefs' hr =>
      obtain ⟨-, known, -, hr', -, -⟩ := hsnap_root _ hdefs
      rw [hr'] at hm'
      cases hm'
  · intro inst path o path' hR hpath
    obtain ⟨hsome, hnone⟩ := h.alphaCellsToken inst path o path'
      hR hpath
    refine ⟨fun w hw => ?_, fun hw => ?_⟩
    · obtain ⟨t, ht, ha⟩ := hsome w hw
      exact ⟨t, ht, hcomponent.2.1 _ t ha⟩
    · rcases hnone hw with ha | ha
      · exact Or.inl (hcomponent.2.1 _ _ ha)
      · exact Or.inr (hcomponent.2.1 _ _ ha)
  · intro w T' except o hholder hsil hnotsil hw hval hstrong hexc
    obtain ⟨x, rfl, hlatest, hepoch⟩ := hexc
    refine Or.inr ⟨x, rfl, hlatest, fun e' he' => ?_⟩
    obtain ⟨hinst, halloc, -⟩ := hepoch e' he'
    refine ⟨hinst, ?_, hholder.place⟩
    by_cases hee : e' = e
    · show h.ghost.allocEpoch x ≤
        (if e' = e then h.ghost.epoch e + 1 else h.ghost.epoch e')
      rw [if_pos hee, ← hee]
      omega
    · show h.ghost.allocEpoch x ≤
        (if e' = e then h.ghost.epoch e + 1 else h.ghost.epoch e')
      rw [if_neg hee]
      exact halloc

  · intro w T' except o hholder hsil hnotsil hw hval hstrong hexc
    obtain ⟨x, rfl, hlatest, hepoch⟩ := hexc
    refine Or.inr ⟨x, rfl, hlatest, fun e' he' => ?_⟩
    obtain ⟨hinst, halloc, -⟩ := hepoch e' he'
    refine ⟨hinst, ?_, hholder.place⟩
    by_cases hee : e' = e
    · show h.ghost.allocEpoch x ≤
        (if e' = e then h.ghost.epoch e + 1 else h.ghost.epoch e')
      rw [if_pos hee, ← hee]
      omega
    · show h.ghost.allocEpoch x ≤
        (if e' = e then h.ghost.epoch e + 1 else h.ghost.epoch e')
      rw [if_neg hee]
      exact halloc


/-- The fragment the PR #455 re-review asks to close first:
straight-line code with Phis, no closures, calls or havoc in the
run. A terminator call may stand in the program as the observation
point; no call step is taken to reach it. Stores and strong updates
are already in, their preservation being proved; zerolog calls and
closures widen the fragment next, one construct at a time. -/
def FragmentOps (p : Prog) : Prop :=
  ∀ (x : Nat) (op : Op), p.ops[x]? = some op →
    match op with
    | Op.phi _ | Op.litParam _ | Op.root _ | Op.fieldAddr _ _
    | Op.indexAddr _ _ | Op.nilConst | Op.load _ | Op.store _ _
    | Op.call _ _ _ => True
    | _ => False

/-- A run in the fragment: no call step is taken. -/
inductive FragmentReach (p : Prog) : CState → Prop where
  | init {s : CState} : CInitial p s → FragmentReach p s
  | step {s t : CState} : FragmentReach p s → CStep p s t →
      (∀ x ei recv fresh, (instrsOf p s.blk)[s.idx]? = some x →
        p.ops[x]? ≠ some (.call ei recv fresh)) →
      FragmentReach p t

/-- The invariant along a fragment run, with no frame or deferred
body ever entered. -/
theorem Inv.of_fragmentReach {p : Prog} (hwf : p.wf = true)
    (hshape : Shape p) (hfrag : FragmentOps p)
    {s : CState} (hs : FragmentReach p s) :
    ∃ h : Inv p s, s.frames = [] ∧ s.defers = [] := by
  unfold FragmentOps at hfrag
  induction hs with
  | init hs =>
    exact ⟨Inv.initial hwf hs, hs.2.2.2.1, hs.2.2.2.2.1⟩
  | step hs hstep hnocall ih =>
    obtain ⟨h, hframes, hdefers⟩ := ih
    cases hstep with
    | unknown hx hop _ _ =>
      exact (hfrag _ _ hop).elim
    | nilConst hx hop =>
      obtain ⟨h', -⟩ := h.step_nilConst hwf hshape hx hop
      exact ⟨h', hframes, hdefers⟩
    | call hx hop _ _ _ =>
      exact absurd hop (hnocall _ _ _ _ hx)
    | litCall hx hop _ =>
      exact (hfrag _ _ hop).elim
    | root hx hop hunused =>
      obtain ⟨h', -⟩ := h.step_root hwf hshape hx hop hunused
      exact ⟨h', hframes, hdefers⟩
    | store hx hop heval hdefs =>
      obtain ⟨h', -⟩ := h.step_store hwf hshape hx hop heval hdefs
      exact ⟨h', hframes, hdefers⟩
    | load hx hop heval =>
      obtain ⟨h', -⟩ := h.step_load hwf hshape hx hop heval
      exact ⟨h', hframes, hdefers⟩
    | mkClosure hx hop =>
      exact (hfrag _ _ hop).elim
    | callFn hx hop _ _ _ =>
      exact (hfrag _ _ hop).elim
    | deferFn hx hop _ _ _ =>
      exact (hfrag _ _ hop).elim
    | skip hx hop hop' =>
      rename_i x op
      obtain ⟨h', -⟩ := h.step_skip hwf hshape hx hop (by
        cases op with | root known => cases known <;> exact hop' | _ => exact hop')
      exact ⟨h', hframes, hdefers⟩
    | enter hidx hsucc hblk =>
      obtain ⟨h', -⟩ := h.step_enter hwf hshape hidx hsucc hblk
      exact ⟨h', hframes, hdefers⟩
    | ret _ _ hframes' =>
      rw [hframes] at hframes'
      cases hframes'
    | popDefer _ _ _ hdefers' =>
      rw [hdefers] at hdefers'
      cases hdefers'
    | escRun _ hm _ _ =>
      exact (hfrag _ _ hm).elim

theorem FragmentReach.to_CReach {p : Prog} {s : CState}
    (hs : FragmentReach p s) : CReach p s := by
  induction hs with
  | init hs => exact CReach.init hs
  | step _ hstep _ ih => exact CReach.step ih hstep

/-- **Soundness on the fragment, end to end.** A silent terminator
or direct log call reached by a fragment run logs an event that is
nil, disabled, or carries the context. This closes the whole
statement — invariant, preservation, terminator — on the fragment
before the remaining constructs widen it. -/
theorem soundness_fragment {p : Prog} (hwf : p.wf = true)
    (hshape : Shape p) (hfrag : FragmentOps p)
    (htyped : ReceiverTyped p)
    {s : CState} (hs : FragmentReach p s)
    {x ei r fresh e}
    (hx : (instrsOf p s.blk)[s.idx]? = some x)
    (hop : p.ops[x]? = some (.call ei (some r) fresh))
    (hcat : catalog[ei]? = some e)
    (heffect : e.effect = .writes ∨ e.effect = .logsDirectly)
    (hdefs : s.defs r)
    (hsilent : silentAt p s.blk s.idx r) :
    LoggedFine s r := by
  obtain ⟨h, -, -⟩ := Inv.of_fragmentReach hwf hshape hfrag hs
  have hreach : CReach p s := hs.to_CReach
  rcases htyped s hreach x ei r fresh e hx hop hcat heffect hdefs with
    hnil | ⟨o, hobj⟩
  · exact Or.inl hnil
  · have ha_eq : h.a = abstractStates p (s.blk, s.idx) := by
      rcases h.alphaPoint with heq | ⟨hnone, -, -, -, -⟩
      · exact heq
      · rw [hx] at hnone
        cases hnone
    obtain ⟨tok, hval, htok⟩ := h.alpha.1 r hdefs
    have htok' : (abstractStates p (s.blk, s.idx)).vals r tok := by
      rw [← ha_eq]
      exact htok
    have hsil : TokenSilent h.a tok := by
      rw [ha_eq]
      exact hsilent tok htok'
    cases tok with
    | nil => rw [hobj] at hval; cases hval
    | obj bobj =>
      have hholder : Holder p h.R s h.a (s.env r) (h.a.vals r) :=
        Holder.env hdefs (h.defsOperandOK r hdefs)
      have hsil_cap : SilentCapable h.a (h.a.vals r) := by
        intro t ht
        rw [ha_eq]
        exact hsilent t (by rw [← ha_eq]; exact ht)
      obtain ⟨pr, hheap, hfine⟩ :=
        h.alpha.2.2.1 (s.env r) (h.a.vals r) hholder hsil_cap
          o bobj hobj htok hval
      exact Or.inr ⟨o, pr, hobj, hheap, hfine⟩
    | addr c => cases hsil
    | unknown => cases hsil

end Abstract
