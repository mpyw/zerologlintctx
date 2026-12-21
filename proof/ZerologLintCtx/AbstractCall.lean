import ZerologLintCtx.AbstractSound

/-!
# Preservation by a zerolog call (#454, step 5)

The `call` case of `Inv` preservation, by `CallEffect`: a call that
changes no heap, a call that makes an object at its own site, and an
in-place call (`Event.Ctx`, `Event.Discard`, `Logger.UpdateContext`)
whose weak write joins into the receiver's objects and their aliases
and whose strong write replaces the provenance of the one object the
receiver must hold.  The transport is
`Inv.transport_sequential_R`; what this file supplies is what the
call wrote.
-/

namespace ZerologLintCtx

namespace Abstract

open Classical

/-! ## What the catalog says of an effect -/

set_option maxRecDepth 10000 in
/-- A call that makes an object on a receiver makes it from a
receiver the program names: the functions that build a value are
the ones with no receiver, and they make an empty, global or stored
object. -/
theorem catalog_makesObject_recv {e : Entry} (he : e ∈ catalog)
    (hmk : makesObject e = true) (hrecv : e.recv ≠ .none) :
    e.effect = .copiesSlot ∨ e.effect = .dropsSlot ∨
    e.effect = .setsSlot false := by
  revert e he hmk hrecv
  decide

set_option maxRecDepth 10000 in
/-- An in-place `Ctx` call is on an event, a `Discard` is on an
event, and an `UpdateContext` is on a Logger: each names its
receiver. -/
theorem catalog_inPlace_recv {e : Entry} (he : e ∈ catalog)
    (heff : e.effect = .setsSlot true ∨ e.effect = .returnsNil ∨
      e.effect = .updatesInPlace) :
    e.recv ≠ .none := by
  revert e he heff
  decide

set_option maxRecDepth 10000 in
/-- A method that returns its receiver, and a terminator, name
their receiver. -/
theorem catalog_returnsSelf_recv {e : Entry} (he : e ∈ catalog)
    (heff : e.effect = .returnsSelf ∨ e.effect = .writes) :
    e.recv ≠ .none := by
  revert e he heff
  decide

/-! ## The transfer of a call, read off -/

/-- The cells a call transfer holds include the cells before it:
a call writes no cell, and a call that makes an object joins nil
into its site's cells.  The havoc of a method call with no
receiver named is not a shape a run takes. -/
theorem callTransfer_cells_old {p : Prog} {s : AState} {x : Nat}
    {e : Entry} {recv : Option Nat} {ctx : CtxVal}
    (hcond : recv ≠ none ∨ e.recv = .none) {c : ACell} {t : Token}
    (ht : s.cells c t) :
    (callTransfer p s x e recv ctx).cells c t := by
  cases recv with
  | none =>
    cases he : e.recv with
    | none =>
      unfold callTransfer
      by_cases hmk : makesObject e = true
      · simp only [he, hmk, if_true, AState.setVal, AState.joinProv]
        exact Or.inl ht
      · by_cases hres : e.result = .none <;>
          simp only [he, hmk, Bool.false_eq_true, if_false, hres,
            if_true, AState.setVal] <;> exact ht
    | _ =>
      rcases hcond with hcond | hcond
      · exact absurd rfl hcond
      · rw [he] at hcond
        cases hcond
  | some r =>
    unfold callTransfer
    cases heff : e.effect with
    | setsSlot b =>
      cases b
      · simp only [heff, AState.setVal, AState.joinProv]
        exact Or.inl ht
      · simp only [heff, AState.setVal]
        exact ht
    | unrelated =>
      by_cases hres : e.result = .none <;>
        simp only [heff, hres, if_true, if_false, AState.setVal] <;>
        exact ht
    | _ =>
      first
        | (simp only [heff, AState.setVal, AState.joinProv]
           exact Or.inl ht)
        | (simp only [heff, AState.setVal]
           exact ht)

/-- A call transfer defines its result id in the abstract state,
whether or not the run's call gives a value: definedness there is
may-definedness over the paths that reach the point. -/
theorem callTransfer_defs_self {p : Prog} {s : AState} {x : Nat}
    {e : Entry} {recv : Option Nat} {ctx : CtxVal} :
    (callTransfer p s x e recv ctx).defs x := by
  unfold callTransfer AState.setVal
  cases recv with
  | none =>
    cases he : e.recv with
    | none =>
      by_cases hmk : makesObject e = true
      · simp only [he, hmk, if_true, AState.joinProv]
        exact Or.inr trivial
      · by_cases hres : e.result = .none <;>
          simp only [he, hmk, Bool.false_eq_true, if_false, hres,
            if_true] <;> exact Or.inr trivial
    | _ =>
      simp only [he]
      exact Or.inr trivial
  | some r =>
    cases heff : e.effect with
    | setsSlot b =>
      cases b <;> simp only [heff, AState.joinProv] <;>
        exact Or.inr trivial
    | unrelated =>
      by_cases hres : e.result = .none <;>
        simp only [heff, hres, if_true, if_false] <;>
        exact Or.inr trivial
    | _ =>
      first
        | (simp only [heff, AState.joinProv]; exact Or.inr trivial)
        | (simp only [heff]; exact Or.inr trivial)

/-- The provenance a call transfer holds includes the provenance
before it, but for the one object an in-place call strongly
updates: the receiver must hold it alone, and its provenance is
replaced.  Every other object keeps what it had, joined with what
the call writes into it. -/
theorem callTransfer_prov_old {p : Prog} {s : AState} {x : Nat}
    {e : Entry} {recv : Option Nat} {ctx : CtxVal}
    (hcond : recv ≠ none ∨ e.recv = .none) {o : AObj}
    {q : Provenance} (hq : s.prov o q)
    (hstrong : e.effect = .setsSlot true ∨
        e.effect = .returnsNil →
      ∀ r, recv = some r →
      ¬ (strongProvObject p r o ∧
        (∀ t, s.vals r t ↔ t = .obj o))) :
    (callTransfer p s x e recv ctx).prov o q := by
  cases recv with
  | none =>
    cases he : e.recv with
    | none =>
      unfold callTransfer
      by_cases hmk : makesObject e = true
      · simp only [he, hmk, if_true, AState.setVal, AState.joinProv]
        exact Or.inl hq
      · by_cases hres : e.result = .none <;>
          simp only [he, hmk, Bool.false_eq_true, if_false, hres,
            if_true, AState.setVal] <;> exact hq
    | _ =>
      rcases hcond with hcond | hcond
      · exact absurd rfl hcond
      · rw [he] at hcond
        cases hcond
  | some r =>
    unfold callTransfer
    cases heff : e.effect with
    | setsSlot b =>
      cases b
      · simp only [heff, AState.setVal, AState.joinProv]
        exact Or.inl hq
      · simp only [heff, AState.setVal]
        by_cases hst : strongProvObject p r o ∧
            (∀ t, s.vals r t ↔ t = .obj o)
        · exact absurd hst (hstrong (Or.inl heff) r rfl)
        · simp only [hst, if_false]
          exact Or.inl hq
    | returnsNil =>
      simp only [heff, AState.setVal]
      by_cases hst : strongProvObject p r o ∧
          (∀ t, s.vals r t ↔ t = .obj o)
      · exact absurd hst (hstrong (Or.inr heff) r rfl)
      · simp only [hst, if_false]
        exact Or.inl hq
    | updatesInPlace =>
      simp only [heff, AState.setVal]
      exact Or.inl hq
    | unrelated =>
      by_cases hres : e.result = .none <;>
        simp only [heff, hres, if_true, if_false, AState.setVal] <;>
        exact hq
    | _ =>
      first
        | (simp only [heff, AState.setVal, AState.joinProv]
           exact Or.inl hq)
        | (simp only [heff, AState.setVal]
           exact hq)

/-! ## The call step, with what the call wrote as hypotheses -/

/-- The state a zerolog call step leaves: the next instruction,
the result at the call's id when it gives one, and the heap the
call left.  The cells, frames and deferred bodies are unchanged. -/
abbrev callNext (s : CState) (x : Nat) (res : Option CVal)
    (heap' : Nat → Option CProv) : CState :=
  { s with
    idx := s.idx + 1,
    env := fun y => if y = x then res.getD (s.env y) else s.env y,
    defs := fun y => (y ≠ x ∧ s.defs y) ∨ (y = x ∧ res.isSome),
    heap := heap' }

/-- A zerolog call step, transported: the obligations that do not
depend on what the call wrote — definedness, the deferred bodies,
the snapshot and root shapes are the caller's, as are holder fine
and the exception witness for the holders the call did not make,
the reading of the result value, and the ghost's latest
allocations.  The cells, frames and deferred bodies are unchanged,
and the environment changes only at the call's own id. -/
theorem Inv.step_call_aux {p : Prog} (hwf : p.wf = true)
    (hshape : Shape p) {s : CState} (h : Inv p s)
    {x ei : Nat} {recv : Option Nat} {fresh : Bool} {e : Entry}
    {heap' : Nat → Option CProv} {res : Option CVal}
    {R' : Nat → AObj → Prop} {ghost' : Ghost}
    (hx : (instrsOf p s.blk)[s.idx]? = some x)
    (hop : p.ops[x]? = some (.call ei recv fresh))
    (hcat : catalog[ei]? = some e)
    (hrecv : match recv with
      | none => e.recv = .none
      | some r => e.recv ≠ .none ∧ s.defs r)
    (hval_mono : ∀ w t,
      ((∃ v, v ≠ x ∧
          ((v ≠ x ∧ s.defs v) ∨ (v = x ∧ res.isSome)) ∧
          w = (if v = x then res.getD (s.env v) else s.env v)) ∨
        (∃ f ∈ s.frames, ∃ v, f.defs v ∧ w = f.env v) ∨
        (∃ m e' env defs v,
          ((m ≠ x ∧ s.defs m) ∨ (m = x ∧ res.isSome)) ∧
          p.ops[m]? = some (Op.mkClosure e') ∧
          (if m = x then res.getD (s.env m) else s.env m) =
            .closure e' env defs ∧ defs v ∧ w = env v) ∨
        (∃ d ∈ s.defers, ∃ v, d.2.2 v ∧ w = d.2.1 v) ∨
        ∃ f ∈ s.frames, ∃ m e' env defs v, f.defs m ∧
          p.ops[m]? = some (Op.mkClosure e') ∧
          f.env m = .closure e' env defs ∧ defs v ∧ w = env v) →
      ValToken p h.R s.iv w t → ValToken p R' s.iv w t)
    (haliasComplete : ∀ o a a', R' o a → R' o a' →
      a = a' ∨ mayAlias p a a' = true)
    (hunknownUnique : ∀ o o' origin ty, R' o (.unknown origin ty) →
      R' o' (.unknown origin ty) → o = o')
    (hunknownOrigin : ∀ o origin ty, R' o (.unknown origin ty) →
      ty = .other 0 ∧ p.ops[origin]? = some (.root false))
    (hsiteOrigin : ∀ o y, R' o (.site y) →
      (∃ ei' recv' fresh', p.ops[y]? = some (.call ei' recv' fresh')) ∨
      p.ops[y]? = some (.root true))
    (hstrongStoreUnique : ∀ addrId c, strongStore p addrId = some c →
      ∀ inst inst', R' inst c.obj → R' inst' c.obj → inst = inst')
    (hdeferShape : ∀ d ∈ s.defers, ∃ m : Nat,
      p.ops[m]? = some (Op.mkClosure d.1) ∧
      (∃ b i y : Nat, (instrsOf p b)[i]? = some y ∧
        p.ops[y]? = some (Op.deferFn d.1)) ∧
      ∀ v, d.2.2 v → capturedBy p d.1 v = true ∧
        ∃ known inst, p.ops[v]? = some (.root known) ∧
          d.2.1 v = .addr inst [] ∧ R' inst (rootObj v known))
    (hholderFine_old : ∀ w T T' except o bobj,
      Holder p R' (callNext s x res heap')
        (abstractStates p (s.blk, s.idx + 1)) w T' →
      Holder p h.R s h.a w T → (∀ t, T t → T' t) →
      (∃ tok, T tok ∧ ValToken p h.R s.iv w tok) →
      SilentExcept (abstractStates p (s.blk, s.idx + 1)) T' except →
      w = .obj o → T' (.obj bobj) →
      ValToken p R' s.iv w (.obj bobj) →
      LoggedFineObj { s with heap := heap' } o ∨
        ((bobj = except ∨ mayAlias p bobj except = true) ∧
          ¬ TokenSilent (abstractStates p (s.blk, s.idx + 1))
            (.obj except) ∧
          R' o except))
    (hexception_old : ∀ w T T' except o,
      Holder p R' (callNext s x res heap')
        (abstractStates p (s.blk, s.idx + 1)) w T' →
      Holder p h.R s h.a w T → (∀ t, T t → T' t) →
      (∃ tok, T tok ∧ ValToken p h.R s.iv w tok) →
      SilentExcept (abstractStates p (s.blk, s.idx + 1)) T' except →
      ¬ TokenSilent (abstractStates p (s.blk, s.idx + 1))
        (.obj except) →
      w = .obj o →
      ValToken p R' s.iv w (.obj except) → StrongAObj p except →
      LoggedFineObj { s with heap := heap' } o ∨
      (∃ y, except = .site y ∧ ghost'.latest y = some o ∧
        ∀ e', (∃ b ∈ bodyBlocks p e', y ∈ instrsOf p b) →
          ghost'.instEpoch o = ghost'.allocEpoch y ∧
          ghost'.allocEpoch y ≤ ghost'.epoch e' ∧
          HolderPlace p R' (callNext s x res heap') w) ∨
      (∃ origin ty, except = .unknown origin ty) ∨
      (abstractStates p (s.blk, s.idx + 1)).prov except .unknown)
    (hholderFine2_old : ∀ w T T' except o bobj,
      Holder2 p R' (callNext s x res heap')
        (abstractStates p (s.blk, s.idx + 1)) w T' →
      Holder2 p h.R s h.a w T → (∀ t, T t → T' t) →
      (∃ tok, T tok ∧ ValToken p h.R s.iv w tok) →
      SilentExcept (abstractStates p (s.blk, s.idx + 1)) T' except →
      w = .obj o → T' (.obj bobj) →
      ValToken p R' s.iv w (.obj bobj) →
      LoggedFineObj { s with heap := heap' } o ∨
        ((bobj = except ∨ mayAlias p bobj except = true) ∧
          ¬ TokenSilent (abstractStates p (s.blk, s.idx + 1))
            (.obj except) ∧ R' o except))
    (hexception2_old : ∀ w T T' except o,
      Holder2 p R' (callNext s x res heap')
        (abstractStates p (s.blk, s.idx + 1)) w T' →
      Holder2 p h.R s h.a w T → (∀ t, T t → T' t) →
      (∃ tok, T tok ∧ ValToken p h.R s.iv w tok) →
      SilentExcept (abstractStates p (s.blk, s.idx + 1)) T' except →
      ¬ TokenSilent (abstractStates p (s.blk, s.idx + 1))
        (.obj except) →
      w = .obj o → ValToken p R' s.iv w (.obj except) →
      StrongAObj p except →
      LoggedFineObj { s with heap := heap' } o ∨
      (∃ y, except = .site y ∧ ghost'.latest y = some o ∧
        ∀ e', (∃ b ∈ bodyBlocks p e', y ∈ instrsOf p b) →
          ghost'.instEpoch o = ghost'.allocEpoch y ∧
          ghost'.allocEpoch y ≤ ghost'.epoch e' ∧
          HolderPlace p R' (callNext s x res heap') w) ∨
      (∃ origin ty, except = .unknown origin ty) ∨
      (abstractStates p (s.blk, s.idx + 1)).prov except .unknown)
    (hsnap : ∀ m e', p.ops[m]? = some (Op.mkClosure e') →
      ((m ≠ x ∧ s.defs m) ∨ (m = x ∧ res.isSome)) →
      ∃ env defs,
        (if m = x then res.getD (s.env m) else s.env m) =
          .closure e' env defs ∧
        ∀ v, defs v → capturedBy p e' v = true ∧
          ((v ≠ x ∧ s.defs v) ∨ (v = x ∧ res.isSome)) ∧
          ∃ known inst, p.ops[v]? = some (.root known) ∧
            env v = .addr inst [] ∧ R' inst (rootObj v known))
    (hrootRel : ∀ r known inst, p.ops[r]? = some (.root known) →
      ((r ≠ x ∧ s.defs r) ∨ (r = x ∧ res.isSome)) →
      (if r = x then res.getD (s.env r) else s.env r) =
        .addr inst [] →
      R' inst (rootObj r known))
    (halphaVals_new : ∀ v, v = x ∨
        (∃ param arg, p.ops[x]? = some (.litCall param arg) ∧
          v = param) →
      ((v ≠ x ∧ s.defs v) ∨ (v = x ∧ res.isSome)) →
      ∃ t, ValToken p R' s.iv
          (if v = x then res.getD (s.env v) else s.env v) t ∧
        (abstractStates p (s.blk, s.idx + 1)).vals v t)
    (horigin_new : ∀ w T, Holder p R' (callNext s x res heap')
        (abstractStates p (s.blk, s.idx + 1)) w T →
        (∃ v, (v = x ∨ ∃ param arg,
            p.ops[x]? = some (.litCall param arg) ∧ v = param) ∧
          ((v ≠ x ∧ s.defs v) ∨ (v = x ∧ res.isSome)) ∧
          w = (if v = x then res.getD (s.env v) else s.env v) ∧
          T = (abstractStates p (s.blk, s.idx + 1)).vals v) ∨
        (∃ m e' env defs v known, m = x ∧
          ((m ≠ x ∧ s.defs m) ∨ (m = x ∧ res.isSome)) ∧
          p.ops[m]? = some (Op.mkClosure e') ∧
          (if m = x then res.getD (s.env m) else s.env m) =
            .closure e' env defs ∧ defs v ∧
          p.ops[v]? = some (.root known) ∧ w = env v ∧
          T = (abstractStates p (e', 0)).vals v) ∨
        (∃ c inst path, T =
            (abstractStates p (s.blk, s.idx + 1)).cells c ∧
          R' inst c.obj ∧ PathCorr s.iv path c.path ∧
          s.cells (inst, path) = some w ∧
          LoadableCell p R' (callNext s x res heap') inst c) →
        (∃ T₀, Holder p h.R s h.a w T₀ ∧ (∀ t, T₀ t → T t) ∧
          ∃ tok, T₀ tok ∧ ValToken p h.R s.iv w tok) ∨
        HolderDirect p R' (callNext s x res heap')
          (abstractStates p (s.blk, s.idx + 1)) ghost' w T)
    (horigin_new2 : ∀ w T, Holder2 p R' (callNext s x res heap')
        (abstractStates p (s.blk, s.idx + 1)) w T →
        (∃ v, (v = x ∨ ∃ param arg,
            p.ops[x]? = some (.litCall param arg) ∧ v = param) ∧
          ((v ≠ x ∧ s.defs v) ∨ (v = x ∧ res.isSome)) ∧
          w = (if v = x then res.getD (s.env v) else s.env v) ∧
          T = (abstractStates p (s.blk, s.idx + 1)).vals v) ∨
        (∃ m e' env defs v known, m = x ∧
          ((m ≠ x ∧ s.defs m) ∨ (m = x ∧ res.isSome)) ∧
          p.ops[m]? = some (Op.mkClosure e') ∧
          (if m = x then res.getD (s.env m) else s.env m) =
            .closure e' env defs ∧ defs v ∧
          p.ops[v]? = some (.root known) ∧ w = env v ∧
          T = (abstractStates p (e', 0)).vals v) ∨
        (∃ c inst path, T =
            (abstractStates p (s.blk, s.idx + 1)).cells c ∧
          R' inst c.obj ∧ PathCorr s.iv path c.path ∧
          s.cells (inst, path) = some w) →
        (∃ T₀, Holder2 p h.R s h.a w T₀ ∧ (∀ t, T₀ t → T t) ∧
          ∃ tok, T₀ tok ∧ ValToken p h.R s.iv w tok) ∨
        HolderDirect p R' (callNext s x res heap')
          (abstractStates p (s.blk, s.idx + 1)) ghost' w T)
    (halphaAddress : ∀ w T, Holder p R' (callNext s x res heap')
        (abstractStates p (s.blk, s.idx + 1)) w T →
        AddressOnly T → ∀ inst path, w = .addr inst path →
        ∃ o path', T (.addr ⟨o, path'⟩) ∧
          ValToken p R' s.iv w (.addr ⟨o, path'⟩) ∧
          (∀ v, s.cells (inst, path) = some v →
            ∃ t, ValToken p R' s.iv v t ∧
              (abstractStates p (s.blk, s.idx + 1)).cells
                ⟨o, path'⟩ t) ∧
          (s.cells (inst, path) = none →
            (abstractStates p (s.blk, s.idx + 1)).cells
                ⟨o, path'⟩ .nil ∨
              (abstractStates p (s.blk, s.idx + 1)).cells
                ⟨o, path'⟩ .unknown))
    (halphaRoot : ∀ r known inst, p.ops[r]? = some (.root known) →
      ((r ≠ x ∧ s.defs r) ∨ (r = x ∧ res.isSome)) →
      (if r = x then res.getD (s.env r) else s.env r) =
        .addr inst [] →
      R' inst (rootObj r known) →
      ∀ path path', PathCorr s.iv path path' →
      (∀ v, s.cells (inst, path) = some v →
        ∃ t, ValToken p R' s.iv v t ∧
          (abstractStates p (s.blk, s.idx + 1)).cells
            ⟨rootObj r known, path'⟩ t) ∧
      (s.cells (inst, path) = none →
        (abstractStates p (s.blk, s.idx + 1)).cells
            ⟨rootObj r known, path'⟩ .nil ∨
          (abstractStates p (s.blk, s.idx + 1)).cells
            ⟨rootObj r known, path'⟩ .unknown))
    (halphaCells : ∀ inst path o path', R' inst o →
      PathCorr s.iv path path' →
      ∀ w T path₀, Holder2 p R' (callNext s x res heap')
        (abstractStates p (s.blk, s.idx + 1)) w T →
        w = .addr inst path₀ →
      (∃ o' path'', T (.addr ⟨o', path''⟩) ∧ R' inst o' ∧
        (∀ v, s.cells (inst, path) = some v →
          ∃ t, ValToken p R' s.iv v t ∧
            (abstractStates p (s.blk, s.idx + 1)).cells
              ⟨o, path'⟩ t) ∧
        (s.cells (inst, path) = none →
          (abstractStates p (s.blk, s.idx + 1)).cells
              ⟨o, path'⟩ .nil ∨
            (abstractStates p (s.blk, s.idx + 1)).cells
              ⟨o, path'⟩ .unknown)) ∨
      (T .unknown ∧
        (∀ v, s.cells (inst, path) = some v →
          ∃ t, ValToken p R' s.iv v t ∧
            ((abstractStates p (s.blk, s.idx + 1)).cells
                ⟨o, path'⟩ t ∨ t = .unknown)) ∧
        (s.cells (inst, path) = none →
          (abstractStates p (s.blk, s.idx + 1)).cells
              ⟨o, path'⟩ .nil ∨
            (abstractStates p (s.blk, s.idx + 1)).cells
              ⟨o, path'⟩ .unknown ∨ True)))
    (halphaCellsToken : ∀ inst path o path', R' inst o →
      PathCorr s.iv path path' →
      (∀ w, s.cells (inst, path) = some w →
        ∃ t, ValToken p R' s.iv w t ∧
          (abstractStates p (s.blk, s.idx + 1)).cells ⟨o, path'⟩ t) ∧
      (s.cells (inst, path) = none →
        (abstractStates p (s.blk, s.idx + 1)).cells ⟨o, path'⟩ .nil ∨
        (abstractStates p (s.blk, s.idx + 1)).cells ⟨o, path'⟩
          .unknown))
    (hexec_ghost : ∀ pt, ghost'.exec pt →
      h.ghost.exec pt ∨ pt = (s.blk, s.idx))
    (hallocExec : ∀ y inst, R' inst (.site y) →
      ∃ pt, ghost'.exec pt ∧ (instrsOf p pt.1)[pt.2]? = some y)
    (hlatestRel : ∀ y inst, ghost'.latest y = some inst →
      R' inst (.site y))
    (hchainLatest : ∀ r y, chainOrigin p p.ops.length r = some y →
      strongObject p y = true →
      ((r ≠ x ∧ s.defs r) ∨ (r = x ∧ res.isSome)) →
      ∀ o, (if r = x then res.getD (s.env r) else s.env r) =
        .obj o → ghost'.latest y = some o) :
    ∃ h' : Inv p (callNext s x res heap'),
      h'.R = R' ∧ h'.ghost = ghost' ∧
      h'.a = abstractStates p (s.blk, s.idx + 1) := by
  have ha_eq : h.a = abstractStates p (s.blk, s.idx) := by
    rcases h.alphaPoint with heq | ⟨hnone, -, -, -, -⟩
    · exact heq
    · rw [hx] at hnone
      cases hnone
  have htok : ∀ ei' r fresh',
      p.ops[x]? = some (.call ei' (some r) fresh') →
      ∃ t, (abstractStates p (s.blk, s.idx)).vals r t := by
    intro ei' r fresh' hcall
    rw [hop] at hcall
    cases hcall
    obtain ⟨-, hdefs_r⟩ := hrecv
    obtain ⟨t, -, ht⟩ := h.alpha.1 r hdefs_r
    exact ⟨t, ha_eq ▸ ht⟩
  refine h.transport_sequential_R hwf hshape hval_mono
    haliasComplete hunknownUnique hunknownOrigin hsiteOrigin
    hstrongStoreUnique hx rfl rfl rfl rfl hdeferShape ?_ ?_ ?_ ?_
    hholderFine_old hexception_old hholderFine2_old
    hexception2_old ?_ hsnap ?_ hrootRel halphaVals_new ?_
    horigin_new horigin_new2 halphaAddress halphaRoot halphaCells
    halphaCellsToken ?_ hallocExec hlatestRel hchainLatest
  · intro d hd
    exact Or.inl hd
  · intro m e hm hdefs
    have hmx : m ≠ x := by
      intro hcon
      subst hcon
      rw [hop] at hm
      cases hm
    exact Or.inl ⟨hmx, hdefs⟩
  · intro v hv
    rcases hv with ⟨-, hv⟩ | ⟨rfl, -⟩
    · exact Or.inl hv
    · exact Or.inr (Or.inl rfl)
  · intro v hvx _
    simp only [hvx, if_false]
  · exact provAll_next_of_transfer hx htok ha_eq h.provAll
  · intro _
    constructor <;> intro b k hcon <;> rw [hop] at hcon <;>
      cases hcon
  · intro v hv
    rcases hv with hv | ⟨param, arg, hlit, -⟩
    · rw [hv]
      apply sequential_defs_le_abstractStates hx
      show (transfer p (abstractStates p (s.blk, s.idx)) x).defs x
      unfold transfer
      simp only [hop, hcat]
      exact callTransfer_defs_self
    · rw [hop] at hlit
      cases hlit
  · intro pt hpt
    rcases hexec_ghost pt hpt with hpt | rfl
    · exact Before.seq (s := s) rfl rfl rfl (h.execBefore pt hpt)
    · exact Before.current_seq (s := s) rfl rfl


/-! ## A call that makes no object: the relation is unchanged -/

/-- The invariant state at an instruction point is the point's
state: the joined return state stands only where no instruction
stands. -/
theorem Inv.a_eq_of_instr {p : Prog} {s : CState} (h : Inv p s)
    {x : Nat} (hx : (instrsOf p s.blk)[s.idx]? = some x) :
    h.a = abstractStates p (s.blk, s.idx) := by
  rcases h.alphaPoint with heq | ⟨hnone, -, -, -, -⟩
  · exact heq
  · rw [hx] at hnone
    cases hnone

/-- A cell token before a call is a cell token after it. -/
theorem Inv.cells_next_call {p : Prog} {s : CState} (h : Inv p s)
    {x ei : Nat} {recv : Option Nat} {fresh : Bool} {e : Entry}
    (hx : (instrsOf p s.blk)[s.idx]? = some x)
    (hop : p.ops[x]? = some (.call ei recv fresh))
    (hcat : catalog[ei]? = some e)
    (hcond : recv ≠ none ∨ e.recv = .none)
    {c : ACell} {t : Token} (ht : h.a.cells c t) :
    (abstractStates p (s.blk, s.idx + 1)).cells c t := by
  apply sequential_cells_le_abstractStates hx
  show (transfer p (abstractStates p (s.blk, s.idx)) x).cells c t
  unfold transfer
  simp only [hop, hcat]
  apply callTransfer_cells_old hcond
  rw [← h.a_eq_of_instr hx]
  exact ht

/-- A value token of another id before a call is a token after
it. -/
theorem Inv.vals_next_call_ne {p : Prog} {s : CState} (h : Inv p s)
    {x y : Nat} (hx : (instrsOf p s.blk)[s.idx]? = some x)
    (hop : ∀ param arg, p.ops[x]? ≠ some (.litCall param arg))
    (hyx : y ≠ x) {t : Token} (ht : h.a.vals y t) :
    (abstractStates p (s.blk, s.idx + 1)).vals y t := by
  apply sequential_vals_le_abstractStates hx
  rw [transfer_vals_ne hyx (fun param arg hlit => absurd hlit
    (hop param arg)), ← h.a_eq_of_instr hx]
  exact ht

/-- A provenance before a call is a provenance after it, but for
the object an in-place call strongly updates. -/
theorem Inv.prov_next_call_old {p : Prog} {s : CState} (h : Inv p s)
    {x ei : Nat} {recv : Option Nat} {fresh : Bool} {e : Entry}
    (hx : (instrsOf p s.blk)[s.idx]? = some x)
    (hop : p.ops[x]? = some (.call ei recv fresh))
    (hcat : catalog[ei]? = some e)
    (hcond : recv ≠ none ∨ e.recv = .none)
    (htok : ∀ ei' r fresh',
      p.ops[x]? = some (.call ei' (some r) fresh') →
      ∃ t, (abstractStates p (s.blk, s.idx)).vals r t)
    {o : AObj} {q : Provenance} (hq : h.a.prov o q)
    (hstrong : e.effect = .setsSlot true ∨
        e.effect = .returnsNil →
      ∀ r, recv = some r →
      ¬ (strongProvObject p r o ∧
        (∀ t, h.a.vals r t ↔ t = .obj o))) :
    (abstractStates p (s.blk, s.idx + 1)).prov o q := by
  apply (sequential_le_abstractStates hx htok).2.2.1
  show (transfer p (abstractStates p (s.blk, s.idx)) x).prov o q
  unfold transfer
  simp only [hop, hcat]
  apply callTransfer_prov_old hcond
  · rw [← h.a_eq_of_instr hx]
    exact hq
  · intro heff r hr hst
    apply hstrong heff r hr
    refine ⟨hst.1, fun t => ?_⟩
    rw [h.a_eq_of_instr hx]
    exact hst.2 t

/-- A loadable cell after a call was loadable before it: its root
is not the call's id. -/
theorem loadableCell_callNext {p : Prog} {R : Nat → AObj → Prop}
    {s : CState} {x ei : Nat} {recv : Option Nat} {fresh : Bool}
    {res : Option CVal} {heap' : Nat → Option CProv}
    (hop : p.ops[x]? = some (.call ei recv fresh))
    {inst : Nat} {c : ACell}
    (hload : LoadableCell p R (callNext s x res heap') inst c) :
    LoadableCell p R s inst c := by
  obtain ⟨r, known, hr, hdefs, henv, hR, hobj⟩ := hload
  have hrx : r ≠ x := by
    intro hcon
    subst hcon
    rw [hop] at hr
    cases hr
  refine ⟨r, known, hr, ?_, ?_, hR, hobj⟩
  · rcases hdefs with ⟨-, hdefs⟩ | ⟨hcon, -⟩
    · exact hdefs
    · exact absurd hcon hrx
  · simp only [hrx, if_false] at henv
    exact henv

/-- A call that makes no object, transported with the relation
unchanged and the ghost recording the executed point.  What the
caller supplies is holder fine and the exception witness for the
old holders, the reading of the result value, where a holder of
the result comes from, the address reading of the result, and
the latest allocation of a chain receiver the call leaves. -/
theorem Inv.step_call_same_R {p : Prog} (hwf : p.wf = true)
    (hshape : Shape p) {s : CState} (h : Inv p s)
    {x ei : Nat} {recv : Option Nat} {fresh : Bool} {e : Entry}
    {heap' : Nat → Option CProv} {res : Option CVal}
    (hx : (instrsOf p s.blk)[s.idx]? = some x)
    (hop : p.ops[x]? = some (.call ei recv fresh))
    (hcat : catalog[ei]? = some e)
    (hrecv : match recv with
      | none => e.recv = .none
      | some r => e.recv ≠ .none ∧ s.defs r)
    (hholderFine_old : ∀ w T T' except o bobj,
      Holder p h.R (callNext s x res heap')
        (abstractStates p (s.blk, s.idx + 1)) w T' →
      Holder p h.R s h.a w T → (∀ t, T t → T' t) →
      (∃ tok, T tok ∧ ValToken p h.R s.iv w tok) →
      SilentExcept (abstractStates p (s.blk, s.idx + 1)) T' except →
      w = .obj o → T' (.obj bobj) →
      ValToken p h.R s.iv w (.obj bobj) →
      LoggedFineObj { s with heap := heap' } o ∨
        ((bobj = except ∨ mayAlias p bobj except = true) ∧
          ¬ TokenSilent (abstractStates p (s.blk, s.idx + 1))
            (.obj except) ∧
          h.R o except))
    (hexception_old : ∀ w T T' except o,
      Holder p h.R (callNext s x res heap')
        (abstractStates p (s.blk, s.idx + 1)) w T' →
      Holder p h.R s h.a w T → (∀ t, T t → T' t) →
      (∃ tok, T tok ∧ ValToken p h.R s.iv w tok) →
      SilentExcept (abstractStates p (s.blk, s.idx + 1)) T' except →
      ¬ TokenSilent (abstractStates p (s.blk, s.idx + 1))
        (.obj except) →
      w = .obj o →
      ValToken p h.R s.iv w (.obj except) → StrongAObj p except →
      LoggedFineObj { s with heap := heap' } o ∨
      (∃ y, except = .site y ∧
        (h.ghost.seqExec (s.blk, s.idx)).latest y = some o ∧
        ∀ e', (∃ b ∈ bodyBlocks p e', y ∈ instrsOf p b) →
          (h.ghost.seqExec (s.blk, s.idx)).instEpoch o =
            (h.ghost.seqExec (s.blk, s.idx)).allocEpoch y ∧
          (h.ghost.seqExec (s.blk, s.idx)).allocEpoch y ≤
            (h.ghost.seqExec (s.blk, s.idx)).epoch e' ∧
          HolderPlace p h.R (callNext s x res heap') w) ∨
      (∃ origin ty, except = .unknown origin ty) ∨
      (abstractStates p (s.blk, s.idx + 1)).prov except .unknown)
    (hholderFine2_old : ∀ w T T' except o bobj,
      Holder2 p h.R (callNext s x res heap')
        (abstractStates p (s.blk, s.idx + 1)) w T' →
      Holder2 p h.R s h.a w T → (∀ t, T t → T' t) →
      (∃ tok, T tok ∧ ValToken p h.R s.iv w tok) →
      SilentExcept (abstractStates p (s.blk, s.idx + 1)) T' except →
      w = .obj o → T' (.obj bobj) →
      ValToken p h.R s.iv w (.obj bobj) →
      LoggedFineObj { s with heap := heap' } o ∨
        ((bobj = except ∨ mayAlias p bobj except = true) ∧
          ¬ TokenSilent (abstractStates p (s.blk, s.idx + 1))
            (.obj except) ∧ h.R o except))
    (hexception2_old : ∀ w T T' except o,
      Holder2 p h.R (callNext s x res heap')
        (abstractStates p (s.blk, s.idx + 1)) w T' →
      Holder2 p h.R s h.a w T → (∀ t, T t → T' t) →
      (∃ tok, T tok ∧ ValToken p h.R s.iv w tok) →
      SilentExcept (abstractStates p (s.blk, s.idx + 1)) T' except →
      ¬ TokenSilent (abstractStates p (s.blk, s.idx + 1))
        (.obj except) →
      w = .obj o → ValToken p h.R s.iv w (.obj except) →
      StrongAObj p except →
      LoggedFineObj { s with heap := heap' } o ∨
      (∃ y, except = .site y ∧
        (h.ghost.seqExec (s.blk, s.idx)).latest y = some o ∧
        ∀ e', (∃ b ∈ bodyBlocks p e', y ∈ instrsOf p b) →
          (h.ghost.seqExec (s.blk, s.idx)).instEpoch o =
            (h.ghost.seqExec (s.blk, s.idx)).allocEpoch y ∧
          (h.ghost.seqExec (s.blk, s.idx)).allocEpoch y ≤
            (h.ghost.seqExec (s.blk, s.idx)).epoch e' ∧
          HolderPlace p h.R (callNext s x res heap') w) ∨
      (∃ origin ty, except = .unknown origin ty) ∨
      (abstractStates p (s.blk, s.idx + 1)).prov except .unknown)
    (halphaVals_new : ∀ v, v = x ∨
        (∃ param arg, p.ops[x]? = some (.litCall param arg) ∧
          v = param) →
      ((v ≠ x ∧ s.defs v) ∨ (v = x ∧ res.isSome)) →
      ∃ t, ValToken p h.R s.iv
          (if v = x then res.getD (s.env v) else s.env v) t ∧
        (abstractStates p (s.blk, s.idx + 1)).vals v t)
    (horigin_env : ∀ w T,
      Holder p h.R (callNext s x res heap')
        (abstractStates p (s.blk, s.idx + 1)) w T →
      w = (if x = x then res.getD (s.env x) else s.env x) →
      T = (abstractStates p (s.blk, s.idx + 1)).vals x →
      ((x ≠ x ∧ s.defs x) ∨ (x = x ∧ res.isSome)) →
      (∃ T₀, Holder p h.R s h.a w T₀ ∧ (∀ t, T₀ t → T t) ∧
        ∃ tok, T₀ tok ∧ ValToken p h.R s.iv w tok) ∨
      HolderDirect p h.R (callNext s x res heap')
        (abstractStates p (s.blk, s.idx + 1))
        (h.ghost.seqExec (s.blk, s.idx)) w T)
    (horigin2_env : ∀ w T,
      Holder2 p h.R (callNext s x res heap')
        (abstractStates p (s.blk, s.idx + 1)) w T →
      w = (if x = x then res.getD (s.env x) else s.env x) →
      T = (abstractStates p (s.blk, s.idx + 1)).vals x →
      ((x ≠ x ∧ s.defs x) ∨ (x = x ∧ res.isSome)) →
      (∃ T₀, Holder2 p h.R s h.a w T₀ ∧ (∀ t, T₀ t → T t) ∧
        ∃ tok, T₀ tok ∧ ValToken p h.R s.iv w tok) ∨
      HolderDirect p h.R (callNext s x res heap')
        (abstractStates p (s.blk, s.idx + 1))
        (h.ghost.seqExec (s.blk, s.idx)) w T)
    (halphaAddress_env : ∀ T, AddressOnly T →
      T = (abstractStates p (s.blk, s.idx + 1)).vals x →
      ((x ≠ x ∧ s.defs x) ∨ (x = x ∧ res.isSome)) →
      ∀ inst path,
        (if x = x then res.getD (s.env x) else s.env x) =
          .addr inst path →
        ∃ o path', T (.addr ⟨o, path'⟩) ∧
          ValToken p h.R s.iv (.addr inst path) (.addr ⟨o, path'⟩) ∧
          (∀ v, s.cells (inst, path) = some v →
            ∃ t, ValToken p h.R s.iv v t ∧
              (abstractStates p (s.blk, s.idx + 1)).cells
                ⟨o, path'⟩ t) ∧
          (s.cells (inst, path) = none →
            (abstractStates p (s.blk, s.idx + 1)).cells
                ⟨o, path'⟩ .nil ∨
              (abstractStates p (s.blk, s.idx + 1)).cells
                ⟨o, path'⟩ .unknown))
    (halphaCells_env : ∀ inst path o path', h.R inst o →
      PathCorr s.iv path path' →
      ∀ T path₀, T = (abstractStates p (s.blk, s.idx + 1)).vals x →
        ((x ≠ x ∧ s.defs x) ∨ (x = x ∧ res.isSome)) →
        (if x = x then res.getD (s.env x) else s.env x) =
          .addr inst path₀ →
      (∃ o' path'', T (.addr ⟨o', path''⟩) ∧ h.R inst o' ∧
        (∀ v, s.cells (inst, path) = some v →
          ∃ t, ValToken p h.R s.iv v t ∧
            (abstractStates p (s.blk, s.idx + 1)).cells
              ⟨o, path'⟩ t) ∧
        (s.cells (inst, path) = none →
          (abstractStates p (s.blk, s.idx + 1)).cells
              ⟨o, path'⟩ .nil ∨
            (abstractStates p (s.blk, s.idx + 1)).cells
              ⟨o, path'⟩ .unknown)) ∨
      (T .unknown ∧
        (∀ v, s.cells (inst, path) = some v →
          ∃ t, ValToken p h.R s.iv v t ∧
            ((abstractStates p (s.blk, s.idx + 1)).cells
                ⟨o, path'⟩ t ∨ t = .unknown)) ∧
        (s.cells (inst, path) = none →
          (abstractStates p (s.blk, s.idx + 1)).cells
              ⟨o, path'⟩ .nil ∨
            (abstractStates p (s.blk, s.idx + 1)).cells
              ⟨o, path'⟩ .unknown ∨ True)))
    (hchainLatest : ∀ r y, chainOrigin p p.ops.length r = some y →
      strongObject p y = true →
      ((r ≠ x ∧ s.defs r) ∨ (r = x ∧ res.isSome)) →
      ∀ o, (if r = x then res.getD (s.env r) else s.env r) =
        .obj o → h.ghost.latest y = some o) :
    ∃ h' : Inv p (callNext s x res heap'),
      h'.R = h.R ∧ h'.ghost = h.ghost.seqExec (s.blk, s.idx) ∧
      h'.a = abstractStates p (s.blk, s.idx + 1) := by
  have hcond : recv ≠ none ∨ e.recv = .none := by
    cases recv with
    | none => exact Or.inr hrecv
    | some r => exact Or.inl (by simp)
  have hcells_next : ∀ c t, h.a.cells c t →
      (abstractStates p (s.blk, s.idx + 1)).cells c t :=
    fun c t ht => h.cells_next_call hx hop hcat hcond ht
  have hvals_next : ∀ y, y ≠ x → ∀ t, h.a.vals y t →
      (abstractStates p (s.blk, s.idx + 1)).vals y t :=
    fun y hyx t ht => h.vals_next_call_ne hx
      (fun param arg hlit => by rw [hop] at hlit; cases hlit)
      hyx ht
  refine h.step_call_aux hwf hshape hx hop hcat hrecv
    (fun w t _ ht => ht) h.aliasComplete h.unknownUnique
    h.unknownOrigin h.siteOrigin h.strongStoreUnique h.deferShape
    hholderFine_old hexception_old hholderFine2_old
    hexception2_old ?_ ?_ halphaVals_new ?_ ?_ ?_ ?_ ?_ ?_
    (fun pt hpt => by
      rcases hpt with hpt | rfl
      · exact Or.inl hpt
      · exact Or.inr rfl)
    (fun y inst hR => by
      obtain ⟨pt, hpt, hy⟩ := h.allocExec y inst hR
      exact ⟨pt, Or.inl hpt, hy⟩)
    h.latestRel hchainLatest
  · intro m e' hm hdefs
    have hmx : m ≠ x := by
      intro hcon
      subst hcon
      rw [hop] at hm
      cases hm
    rcases hdefs with ⟨-, hdefs⟩ | ⟨hcon, -⟩
    · obtain ⟨env, defs, henv, hshape'⟩ := h.snapShape m e' hm hdefs
      refine ⟨env, defs, ?_, fun v hv => ?_⟩
      · simp only [hmx, if_false]
        exact henv
      · obtain ⟨hcap, hdefsv, known, inst, hr, henvv, hR⟩ :=
          hshape' v hv
        have hvx : v ≠ x := by
          intro hcon
          subst hcon
          rw [hop] at hr
          cases hr
        exact ⟨hcap, Or.inl ⟨hvx, hdefsv⟩, known, inst, hr, henvv,
          hR⟩
    · exact absurd hcon hmx
  · intro r known inst hr hdefs henv
    have hrx : r ≠ x := by
      intro hcon
      subst hcon
      rw [hop] at hr
      cases hr
    rcases hdefs with ⟨-, hdefs⟩ | ⟨hcon, -⟩
    · simp only [hrx, if_false] at henv
      exact h.rootRel r known inst hr hdefs henv
    · exact absurd hcon hrx
  · intro w T hholder hcase
    rcases hcase with ⟨v, hv, hdefs, hw, hT⟩ |
      ⟨m, e', env, defs, v, known, rfl, -, hm, -, -, -, -, -⟩ |
      ⟨c, inst, path, hT, hR, hpath, hcell, hload⟩
    · rcases hv with rfl | ⟨param, arg, hlit, -⟩
      · exact horigin_env w T hholder hw hT hdefs
      · rw [hop] at hlit
        cases hlit
    · rw [hop] at hm
      cases hm
    · refine Or.inl ⟨h.a.cells c,
        Holder.cell hR hpath hcell
          (loadableCell_callNext hop hload),
        fun t ht => by rw [hT]; exact hcells_next c t ht, ?_⟩
      exact h.holder_token_exists
        (Holder.cell hR hpath hcell
          (loadableCell_callNext hop hload))
  · intro w T hholder hcase
    rcases hcase with ⟨v, hv, hdefs, hw, hT⟩ |
      ⟨m, e', env, defs, v, known, rfl, -, hm, -, -, -, -, -⟩ |
      ⟨c, inst, path, hT, hR, hpath, hcell⟩
    · rcases hv with rfl | ⟨param, arg, hlit, -⟩
      · exact horigin2_env w T hholder hw hT hdefs
      · rw [hop] at hlit
        cases hlit
    · rw [hop] at hm
      cases hm
    · refine Or.inl ⟨h.a.cells c,
        Holder2.cell hR hpath hcell,
        fun t ht => by rw [hT]; exact hcells_next c t ht, ?_⟩
      exact h.holder2_token_exists (Holder2.cell hR hpath hcell)
  · intro w T hholder haddrOnly inst path hw
    have horigin : (∃ T₀, Holder p h.R s h.a w T₀ ∧
        ∀ t, T₀ t → T t) ∨
        (w = (if x = x then res.getD (s.env x) else s.env x) ∧
          T = (abstractStates p (s.blk, s.idx + 1)).vals x ∧
          ((x ≠ x ∧ s.defs x) ∨ (x = x ∧ res.isSome))) := by
      cases hholder with
      | env hdefs hok =>
        rename_i v
        by_cases hvx : v = x
        · subst hvx
          exact Or.inr ⟨rfl, rfl, hdefs⟩
        · rcases hdefs with ⟨-, hdefs⟩ | ⟨hcon, -⟩
          · refine Or.inl ⟨h.a.vals v, ?_,
              fun t ht => hvals_next v hvx t ht⟩
            simp only [hvx, if_false]
            exact Holder.env hdefs hok
          · exact absurd hcon hvx
      | cell hR hpath hcell hload =>
        rename_i c inst₀ path₀
        exact Or.inl ⟨h.a.cells c,
          Holder.cell hR hpath hcell
            (loadableCell_callNext hop hload),
          fun t ht => hcells_next c t ht⟩
      | frame hf hdefs hok =>
        rename_i f v
        exact Or.inl ⟨_, Holder.frame hf hdefs hok, fun t ht => ht⟩
      | defer hd hdefs hr =>
        rename_i d v known
        exact Or.inl ⟨_, Holder.defer hd hdefs hr, fun t ht => ht⟩
      | snap hdefs hm henv hdefs' hr =>
        rename_i m e' v env defs known
        have hmx : m ≠ x := by
          intro hcon
          subst hcon
          rw [hop] at hm
          cases hm
        rcases hdefs with ⟨-, hdefs⟩ | ⟨hcon, -⟩
        · have henv_old : s.env m = .closure e' env defs := by
            simp only [hmx, if_false] at henv
            exact henv
          exact Or.inl ⟨_, Holder.snap hdefs hm henv_old hdefs' hr,
            fun t ht => ht⟩
        · exact absurd hcon hmx
    rcases horigin with ⟨T₀, hholder₀, hsub⟩ | ⟨hw', hT, hdefs'⟩
    · have haddr₀ : AddressOnly T₀ :=
        fun t ht => haddrOnly t (hsub t ht)
      obtain ⟨o, path', htok, hval, hread⟩ :=
        h.alpha.2.2.2.1 w T₀ hholder₀ haddr₀ inst path hw
      refine ⟨o, path', hsub _ htok, hval, ?_, ?_⟩
      · intro v hcell
        obtain ⟨t, ht, ha⟩ := hread.1 v hcell
        exact ⟨t, ht, hcells_next _ t ha⟩
      · intro hcell
        rcases hread.2 hcell with ha | ha
        · exact Or.inl (hcells_next _ _ ha)
        · exact Or.inr (hcells_next _ _ ha)
    · subst hw'
      rw [hw]
      exact halphaAddress_env T haddrOnly hT hdefs' inst path hw
  · intro r known inst hr hdefs henv hRr path path' hpath
    have hrx : r ≠ x := by
      intro hcon
      subst hcon
      rw [hop] at hr
      cases hr
    rcases hdefs with ⟨-, hdefs⟩ | ⟨hcon, -⟩
    · simp only [hrx, if_false] at henv
      have hread := h.alpha.2.2.2.2.1 r known inst hr hdefs henv hRr
        path path' hpath
      constructor
      · intro v hcell
        obtain ⟨t, ht, ha⟩ := hread.1 v hcell
        exact ⟨t, ht, hcells_next _ t ha⟩
      · intro hcell
        rcases hread.2 hcell with ha | ha
        · exact Or.inl (hcells_next _ _ ha)
        · exact Or.inr (hcells_next _ _ ha)
    · exact absurd hcon hrx
  · intro inst path o path' hR hpath w T path₀ hholder hw
    have horigin : (∃ T₀, Holder2 p h.R s h.a w T₀ ∧
        ∀ t, T₀ t → T t) ∨
        (w = (if x = x then res.getD (s.env x) else s.env x) ∧
          T = (abstractStates p (s.blk, s.idx + 1)).vals x ∧
          ((x ≠ x ∧ s.defs x) ∨ (x = x ∧ res.isSome))) := by
      cases hholder with
      | env hdefs hok =>
        rename_i v
        by_cases hvx : v = x
        · subst hvx
          exact Or.inr ⟨rfl, rfl, hdefs⟩
        · rcases hdefs with ⟨-, hdefs⟩ | ⟨hcon, -⟩
          · refine Or.inl ⟨h.a.vals v, ?_,
              fun t ht => hvals_next v hvx t ht⟩
            simp only [hvx, if_false]
            exact Holder2.env hdefs hok
          · exact absurd hcon hvx
      | cell hRcc hpathcc hcell =>
        rename_i c inst₀ path₁
        exact Or.inl ⟨h.a.cells c, Holder2.cell hRcc hpathcc hcell,
          fun t ht => hcells_next c t ht⟩
      | frame hf hdefs hok =>
        rename_i f v
        exact Or.inl ⟨_, Holder2.frame hf hdefs hok, fun t ht => ht⟩
      | defer hd hdefs hr =>
        rename_i d v known
        exact Or.inl ⟨_, Holder2.defer hd hdefs hr, fun t ht => ht⟩
      | snap hdefs hm henv hdefs' hr =>
        rename_i m e' v env defs known
        have hmx : m ≠ x := by
          intro hcon
          subst hcon
          rw [hop] at hm
          cases hm
        rcases hdefs with ⟨-, hdefs⟩ | ⟨hcon, -⟩
        · have henv_old : s.env m = .closure e' env defs := by
            simp only [hmx, if_false] at henv
            exact henv
          exact Or.inl ⟨_, Holder2.snap hdefs hm henv_old hdefs' hr,
            fun t ht => ht⟩
        · exact absurd hcon hmx
    rcases horigin with ⟨T₀, hholder₀, hsub⟩ | ⟨hw', hT, hdefs'⟩
    · rcases h.alpha.2.2.2.2.2 inst path o path' hR hpath w T₀ path₀
          hholder₀ hw with
        ⟨o', path'', htok, hR₀, hsome, hnone⟩ |
        ⟨hunknown₀, hsome, hnone⟩
      · refine Or.inl ⟨o', path'', hsub _ htok, hR₀, ?_, ?_⟩
        · intro v hcell
          obtain ⟨t, ht, ha⟩ := hsome v hcell
          exact ⟨t, ht, hcells_next _ t ha⟩
        · intro hcell
          rcases hnone hcell with ha | ha
          · exact Or.inl (hcells_next _ _ ha)
          · exact Or.inr (hcells_next _ _ ha)
      · refine Or.inr ⟨hsub _ hunknown₀, ?_, ?_⟩
        · intro v hcell
          obtain ⟨t, ht, ha⟩ := hsome v hcell
          rcases ha with ha | rfl
          · exact ⟨t, ht, Or.inl (hcells_next _ t ha)⟩
          · exact ⟨.unknown, ht, Or.inr rfl⟩
        · intro hcell
          rcases hnone hcell with ha | ha | ha
          · exact Or.inl (hcells_next _ _ ha)
          · exact Or.inr (Or.inl (hcells_next _ _ ha))
          · exact Or.inr (Or.inr ha)
    · subst hw'
      exact halphaCells_env inst path o path' hR hpath T path₀ hT hdefs' hw
  · intro inst path o path' hR hpath
    obtain ⟨hsome, hnone⟩ := h.alphaCellsToken inst path o path'
      hR hpath
    refine ⟨fun w hw => ?_, fun hw => ?_⟩
    · obtain ⟨t, ht, ha⟩ := hsome w hw
      exact ⟨t, ht, hcells_next _ t ha⟩
    · rcases hnone hw with ha | ha
      · exact Or.inl (hcells_next _ _ ha)
      · exact Or.inr (hcells_next _ _ ha)


/-- A call that leaves the heap as it was and strongly updates no
object: provenance only grows, so holder fine and the exception
witness carry over.  The caller supplies the reading of the
result value, where a holder of it comes from, its address
reading, and the latest allocation of a chain receiver it
leaves. -/
theorem Inv.step_call_heap_same {p : Prog} (hwf : p.wf = true)
    (hshape : Shape p) {s : CState} (h : Inv p s)
    {x ei : Nat} {recv : Option Nat} {fresh : Bool} {e : Entry}
    {res : Option CVal}
    (hx : (instrsOf p s.blk)[s.idx]? = some x)
    (hop : p.ops[x]? = some (.call ei recv fresh))
    (hcat : catalog[ei]? = some e)
    (hrecv : match recv with
      | none => e.recv = .none
      | some r => e.recv ≠ .none ∧ s.defs r)
    (hstrong_neg : e.effect = .setsSlot true ∨
        e.effect = .returnsNil →
      ∀ o r, recv = some r →
      ¬ (strongProvObject p r o ∧
        (∀ t, h.a.vals r t ↔ t = .obj o)))
    (halphaVals_new : ∀ v, v = x ∨
        (∃ param arg, p.ops[x]? = some (.litCall param arg) ∧
          v = param) →
      ((v ≠ x ∧ s.defs v) ∨ (v = x ∧ res.isSome)) →
      ∃ t, ValToken p h.R s.iv
          (if v = x then res.getD (s.env v) else s.env v) t ∧
        (abstractStates p (s.blk, s.idx + 1)).vals v t)
    (horigin_env : ∀ w T,
      Holder p h.R (callNext s x res s.heap)
        (abstractStates p (s.blk, s.idx + 1)) w T →
      w = (if x = x then res.getD (s.env x) else s.env x) →
      T = (abstractStates p (s.blk, s.idx + 1)).vals x →
      ((x ≠ x ∧ s.defs x) ∨ (x = x ∧ res.isSome)) →
      (∃ T₀, Holder p h.R s h.a w T₀ ∧ (∀ t, T₀ t → T t) ∧
        ∃ tok, T₀ tok ∧ ValToken p h.R s.iv w tok) ∨
      HolderDirect p h.R (callNext s x res s.heap)
        (abstractStates p (s.blk, s.idx + 1))
        (h.ghost.seqExec (s.blk, s.idx)) w T)
    (horigin2_env : ∀ w T,
      Holder2 p h.R (callNext s x res s.heap)
        (abstractStates p (s.blk, s.idx + 1)) w T →
      w = (if x = x then res.getD (s.env x) else s.env x) →
      T = (abstractStates p (s.blk, s.idx + 1)).vals x →
      ((x ≠ x ∧ s.defs x) ∨ (x = x ∧ res.isSome)) →
      (∃ T₀, Holder2 p h.R s h.a w T₀ ∧ (∀ t, T₀ t → T t) ∧
        ∃ tok, T₀ tok ∧ ValToken p h.R s.iv w tok) ∨
      HolderDirect p h.R (callNext s x res s.heap)
        (abstractStates p (s.blk, s.idx + 1))
        (h.ghost.seqExec (s.blk, s.idx)) w T)
    (halphaAddress_env : ∀ T, AddressOnly T →
      T = (abstractStates p (s.blk, s.idx + 1)).vals x →
      ((x ≠ x ∧ s.defs x) ∨ (x = x ∧ res.isSome)) →
      ∀ inst path,
        (if x = x then res.getD (s.env x) else s.env x) =
          .addr inst path →
        ∃ o path', T (.addr ⟨o, path'⟩) ∧
          ValToken p h.R s.iv (.addr inst path) (.addr ⟨o, path'⟩) ∧
          (∀ v, s.cells (inst, path) = some v →
            ∃ t, ValToken p h.R s.iv v t ∧
              (abstractStates p (s.blk, s.idx + 1)).cells
                ⟨o, path'⟩ t) ∧
          (s.cells (inst, path) = none →
            (abstractStates p (s.blk, s.idx + 1)).cells
                ⟨o, path'⟩ .nil ∨
              (abstractStates p (s.blk, s.idx + 1)).cells
                ⟨o, path'⟩ .unknown))
    (halphaCells_env : ∀ inst path o path', h.R inst o →
      PathCorr s.iv path path' →
      ∀ T path₀, T = (abstractStates p (s.blk, s.idx + 1)).vals x →
        ((x ≠ x ∧ s.defs x) ∨ (x = x ∧ res.isSome)) →
        (if x = x then res.getD (s.env x) else s.env x) =
          .addr inst path₀ →
      (∃ o' path'', T (.addr ⟨o', path''⟩) ∧ h.R inst o' ∧
        (∀ v, s.cells (inst, path) = some v →
          ∃ t, ValToken p h.R s.iv v t ∧
            (abstractStates p (s.blk, s.idx + 1)).cells
              ⟨o, path'⟩ t) ∧
        (s.cells (inst, path) = none →
          (abstractStates p (s.blk, s.idx + 1)).cells
              ⟨o, path'⟩ .nil ∨
            (abstractStates p (s.blk, s.idx + 1)).cells
              ⟨o, path'⟩ .unknown)) ∨
      (T .unknown ∧
        (∀ v, s.cells (inst, path) = some v →
          ∃ t, ValToken p h.R s.iv v t ∧
            ((abstractStates p (s.blk, s.idx + 1)).cells
                ⟨o, path'⟩ t ∨ t = .unknown)) ∧
        (s.cells (inst, path) = none →
          (abstractStates p (s.blk, s.idx + 1)).cells
              ⟨o, path'⟩ .nil ∨
            (abstractStates p (s.blk, s.idx + 1)).cells
              ⟨o, path'⟩ .unknown ∨ True)))
    (hchainLatest : ∀ r y, chainOrigin p p.ops.length r = some y →
      strongObject p y = true →
      ((r ≠ x ∧ s.defs r) ∨ (r = x ∧ res.isSome)) →
      ∀ o, (if r = x then res.getD (s.env r) else s.env r) =
        .obj o → h.ghost.latest y = some o) :
    ∃ h' : Inv p (callNext s x res s.heap),
      h'.R = h.R ∧ h'.ghost = h.ghost.seqExec (s.blk, s.idx) ∧
      h'.a = abstractStates p (s.blk, s.idx + 1) := by
  have hcond : recv ≠ none ∨ e.recv = .none := by
    cases recv with
    | none => exact Or.inr hrecv
    | some r => exact Or.inl (by simp)
  have htok : ∀ ei' r fresh',
      p.ops[x]? = some (.call ei' (some r) fresh') →
      ∃ t, (abstractStates p (s.blk, s.idx)).vals r t := by
    intro ei' r fresh' hcall
    rw [hop] at hcall
    cases hcall
    obtain ⟨-, hdefs_r⟩ := hrecv
    obtain ⟨t, -, ht⟩ := h.alpha.1 r hdefs_r
    rw [← h.a_eq_of_instr hx]
    exact ⟨t, ht⟩
  have hle : ∀ o q, h.a.prov o q →
      (abstractStates p (s.blk, s.idx + 1)).prov o q :=
    fun o q hq => h.prov_next_call_old hx hop hcat hcond htok hq
      (fun heff => hstrong_neg heff o)
  have hprov : ∀ w T, Holder p h.R s h.a w T → ∀ except,
      SilentExcept (abstractStates p (s.blk, s.idx + 1)) T except →
      ∀ o, T (.obj o) → ∃ q, h.a.prov o q :=
    fun w T hholder except hsil o ht =>
      h.provTokens w T hholder _ (Or.inr (Or.inl ⟨except, hsil⟩))
        o ht
  have hprov2 : ∀ w T, Holder2 p h.R s h.a w T → ∀ except,
      SilentExcept (abstractStates p (s.blk, s.idx + 1)) T except →
      ∀ o, T (.obj o) → ∃ q, h.a.prov o q :=
    fun w T _ _ _ o _ => h.provAll o
  refine h.step_call_same_R hwf hshape hx hop hcat hrecv ?_ ?_ ?_ ?_
    halphaVals_new horigin_env horigin2_env halphaAddress_env
    halphaCells_env hchainLatest
  · intro w T T' except o bobj hholder' hholder hsub htokexists hsil
      hw htok' hval
    exact h.holderFine_of_le hle hprov hholder hsub htokexists hsil
      hw htok' hval
  · intro w T T' except o hholder' hholder hsub htokexists hsil
      hnotsil hw hval hstrong
    rcases h.exceptionLatest_of_le hle hprov hholder hsub htokexists
        hsil hnotsil hw hval hstrong with
      hfine | ⟨y, hy, hlatest, hepoch⟩ | hunknown | hprovunk
    · exact Or.inl hfine
    · refine Or.inr (Or.inl ⟨y, hy, hlatest, fun e' he' => ?_⟩)
      obtain ⟨hinst, hle', -⟩ := hepoch e' he'
      exact ⟨hinst, hle', hholder'.place⟩
    · exact Or.inr (Or.inr (Or.inl hunknown))
    · exact Or.inr (Or.inr (Or.inr hprovunk))
  · intro w T T' except o bobj hholder' hholder hsub htokexists hsil
      hw htok' hval
    exact h.holderFine2_of_le hle hprov2 hholder hsub htokexists hsil
      hw htok' hval
  · intro w T T' except o hholder' hholder hsub htokexists hsil
      hnotsil hw hval hstrong
    rcases h.exceptionLatest2_of_le hle hprov2 hholder hsub
        htokexists hsil hnotsil hw hval hstrong with
      hfine | ⟨y, hy, hlatest, hepoch⟩ | hunknown | hprovunk
    · exact Or.inl hfine
    · refine Or.inr (Or.inl ⟨y, hy, hlatest, fun e' he' => ?_⟩)
      obtain ⟨hinst, hle', -⟩ := hepoch e' he'
      exact ⟨hinst, hle', hholder'.place⟩
    · exact Or.inr (Or.inr (Or.inl hunknown))
    · exact Or.inr (Or.inr (Or.inr hprovunk))


/-! ## The chain origin of a call's result -/

/-- One more fuel does not change a chain origin that is found:
the receiver a chain steps back to is found with the fuel the
step spent. -/
theorem chainOrigin_succ {p : Prog} : ∀ f y z,
    chainOrigin p f y = some z → chainOrigin p (f + 1) y = some z := by
  intro f
  induction f with
  | zero => intro y z h; cases h
  | succ f ih =>
    intro y z h
    have hstep : chainOrigin p (f + 1 + 1) y =
        match p.ops[y]? with
        | some (.call ei (some r) _) =>
          match catalog[ei]? with
          | some e =>
            if e.effect = .returnsSelf ∨
                e.effect = .setsSlot true then
              chainOrigin p (f + 1) r
            else if makesObject e then some y
            else none
          | none => none
        | some (.call ei none _) =>
          match catalog[ei]? with
          | some e => if makesObject e then some y else none
          | none => none
        | _ => none := rfl
    rw [hstep]
    unfold chainOrigin at h
    cases hop : p.ops[y]? with
    | none => simp only [hop] at h; cases h
    | some op =>
      cases op with
      | call ei recv fresh =>
        cases recv with
        | none =>
          cases hcat : catalog[ei]? with
          | none => simp only [hop, hcat] at h ⊢; cases h
          | some e =>
            simp only [hop, hcat] at h ⊢
            by_cases hmk : makesObject e = true
            · simp only [hmk, if_true] at h ⊢
              exact h
            · simp only [hmk, Bool.false_eq_true, if_false] at h
              cases h
        | some r =>
          cases hcat : catalog[ei]? with
          | none => simp only [hop, hcat] at h ⊢; cases h
          | some e =>
            simp only [hop, hcat] at h ⊢
            by_cases hback : e.effect = .returnsSelf ∨
                e.effect = .setsSlot true
            · simp only [hback, if_true] at h ⊢
              exact ih r z h
            · simp only [hback, if_false] at h ⊢
              by_cases hmk : makesObject e = true
              · simp only [hmk, if_true] at h ⊢
                exact h
              · simp only [hmk, Bool.false_eq_true, if_false] at h
                cases h
      | _ => simp only [hop] at h; cases h

/-- More fuel does not change a chain origin that is found. -/
theorem chainOrigin_add {p : Prog} : ∀ k f y z,
    chainOrigin p f y = some z → chainOrigin p (f + k) y = some z := by
  intro k
  induction k with
  | zero => intro f y z h; simpa using h
  | succ k ih =>
    intro f y z h
    have h' := chainOrigin_succ (f + k) y z (ih f y z h)
    have hfk : f + (k + 1) = f + k + 1 := by
      rw [Nat.add_assoc]
    rwa [hfk]

/-- A call that makes no object and does not return its receiver
leaves a result with no chain origin. -/
theorem chainOrigin_call_none {p : Prog} {x ei : Nat}
    {recv : Option Nat} {fresh : Bool} {e : Entry}
    (hop : p.ops[x]? = some (.call ei recv fresh))
    (hcat : catalog[ei]? = some e)
    (hmk : makesObject e = false)
    (hback : e.effect ≠ .returnsSelf ∧
      e.effect ≠ .setsSlot true) :
    chainOrigin p p.ops.length x = none := by
  cases hlen : p.ops.length with
  | zero =>
    have hlt : x < p.ops.length := by
      rcases Nat.lt_or_ge x p.ops.length with hlt | hge
      · exact hlt
      · rw [List.getElem?_eq_none hge] at hop
        cases hop
    rw [hlen] at hlt
    exact absurd hlt (Nat.not_lt_zero x)
  | succ f =>
    unfold chainOrigin
    simp only [hop]
    cases recv with
    | none =>
      simp only [hcat, hmk, Bool.false_eq_true, if_false]
    | some r =>
      have hnot : ¬ (e.effect = .returnsSelf ∨
          e.effect = .setsSlot true) :=
        fun h => h.elim hback.1 hback.2
      simp only [hcat, hnot, if_false, hmk, Bool.false_eq_true]

/-- A call that makes an object leaves a result whose chain
origin is its own site. -/
theorem chainOrigin_call_making {p : Prog} {x ei : Nat}
    {recv : Option Nat} {fresh : Bool} {e : Entry}
    (hop : p.ops[x]? = some (.call ei recv fresh))
    (hcat : catalog[ei]? = some e)
    (hmk : makesObject e = true)
    (hback : e.effect ≠ .returnsSelf ∧
      e.effect ≠ .setsSlot true) :
    chainOrigin p p.ops.length x = some x := by
  cases hlen : p.ops.length with
  | zero =>
    have hlt : x < p.ops.length := by
      rcases Nat.lt_or_ge x p.ops.length with hlt | hge
      · exact hlt
      · rw [List.getElem?_eq_none hge] at hop
        cases hop
    rw [hlen] at hlt
    exact absurd hlt (Nat.not_lt_zero x)
  | succ f =>
    unfold chainOrigin
    simp only [hop]
    cases recv with
    | none =>
      simp only [hcat, hmk, if_true]
    | some r =>
      have hnot : ¬ (e.effect = .returnsSelf ∨
          e.effect = .setsSlot true) :=
        fun h => h.elim hback.1 hback.2
      simp only [hcat, hnot, if_false, hmk, if_true]

/-- A call that returns its receiver, or a `Ctx` call in place,
leaves a result whose chain origin is the receiver's. -/
theorem chainOrigin_call_back {p : Prog} {x ei r : Nat}
    {fresh : Bool} {e : Entry} {y : Nat}
    (hop : p.ops[x]? = some (.call ei (some r) fresh))
    (hcat : catalog[ei]? = some e)
    (hback : e.effect = .returnsSelf ∨
      e.effect = .setsSlot true)
    (h : chainOrigin p p.ops.length x = some y) :
    chainOrigin p p.ops.length r = some y := by
  cases hlen : p.ops.length with
  | zero =>
    have hlt : x < p.ops.length := by
      rcases Nat.lt_or_ge x p.ops.length with hlt | hge
      · exact hlt
      · rw [List.getElem?_eq_none hge] at hop
        cases hop
    rw [hlen] at hlt
    exact absurd hlt (Nat.not_lt_zero x)
  | succ f =>
    rw [hlen] at h
    unfold chainOrigin at h
    simp only [hop, hcat, hback, if_true] at h
    have := chainOrigin_add 1 f r y h
    exact this

/-- A token the call transfer gives the call's id is a token of
that id at the next point. -/
theorem vals_next_call {p : Prog} {s : CState} {x ei : Nat}
    {recv : Option Nat} {fresh : Bool} {e : Entry}
    (hx : (instrsOf p s.blk)[s.idx]? = some x)
    (hop : p.ops[x]? = some (.call ei recv fresh))
    (hcat : catalog[ei]? = some e) {t : Token}
    (ht : (callTransfer p (abstractStates p (s.blk, s.idx)) x e recv
      (ctxOfBool fresh)).vals x t) :
    (abstractStates p (s.blk, s.idx + 1)).vals x t := by
  apply sequential_vals_le_abstractStates hx
  show (transfer p (abstractStates p (s.blk, s.idx)) x).vals x t
  unfold transfer
  simp only [hop, hcat]
  exact ht


/-! ## A call that leaves the heap as it was, by its result -/

/-- A terminator, a direct log and an unrelated call with no
result: the heap is as it was and the call's id is undefined
after it, so no holder of the result stands. -/
theorem Inv.step_call_no_result {p : Prog} (hwf : p.wf = true)
    (hshape : Shape p) {s : CState} (h : Inv p s)
    {x ei : Nat} {recv : Option Nat} {fresh : Bool} {e : Entry}
    (hx : (instrsOf p s.blk)[s.idx]? = some x)
    (hop : p.ops[x]? = some (.call ei recv fresh))
    (hcat : catalog[ei]? = some e)
    (hrecv : match recv with
      | none => e.recv = .none
      | some r => e.recv ≠ .none ∧ s.defs r)
    (heffect : e.effect = .writes ∨ e.effect = .logsDirectly ∨
      e.effect = .unrelated) :
    ∃ h' : Inv p (callNext s x none s.heap),
      h'.R = h.R ∧ h'.ghost = h.ghost.seqExec (s.blk, s.idx) ∧
      h'.a = abstractStates p (s.blk, s.idx + 1) := by
  have hmk : makesObject e = false := by
    unfold makesObject
    rcases heffect with he | he | he <;> simp only [he]
  have hback : e.effect ≠ .returnsSelf ∧
      e.effect ≠ .setsSlot true := by
    rcases heffect with he | he | he <;>
      constructor <;> intro hcon <;> rw [he] at hcon <;> cases hcon
  refine h.step_call_heap_same hwf hshape hx hop hcat hrecv ?_ ?_ ?_
    ?_ ?_ ?_ ?_
  · intro heff
    rcases heff with heff | heff <;>
      rcases heffect with he | he | he <;> rw [he] at heff <;>
      cases heff
  · intro v hv hdefs
    rcases hv with rfl | ⟨param, arg, hlit, -⟩
    · rcases hdefs with ⟨hcon, -⟩ | ⟨-, hres⟩
      · exact absurd rfl hcon
      · cases hres
    · rw [hop] at hlit
      cases hlit
  · intro w T hholder hw hT hdefs
    rcases hdefs with ⟨hcon, -⟩ | ⟨-, hres⟩
    · exact absurd rfl hcon
    · cases hres
  · intro w T hholder hw hT hdefs
    rcases hdefs with ⟨hcon, -⟩ | ⟨-, hres⟩
    · exact absurd rfl hcon
    · cases hres
  · intro T haddr hT hdefs
    rcases hdefs with ⟨hcon, -⟩ | ⟨-, hres⟩
    · exact absurd rfl hcon
    · cases hres
  · intro inst path o path' hR hpath T path₀ hT hdefs
    rcases hdefs with ⟨hcon, -⟩ | ⟨-, hres⟩
    · exact absurd rfl hcon
    · cases hres
  · intro r y hchain hstrong hdefs o henv
    by_cases hrx : r = x
    · subst hrx
      rw [chainOrigin_call_none hop hcat hmk hback] at hchain
      cases hchain
    · rcases hdefs with ⟨-, hdefs⟩ | ⟨hcon, -⟩
      · simp only [hrx, if_false] at henv
        exact h.chainLatest r y hchain hstrong hdefs o henv
      · exact absurd hcon hrx

/-- A call on a nil receiver that returns nil — a chain method, a
`Ctx` call, a copy, a `Discard`: the heap is as it was and the
result holds the nil token. -/
theorem Inv.step_call_nil_result {p : Prog} (hwf : p.wf = true)
    (hshape : Shape p) {s : CState} (h : Inv p s)
    {x ei r : Nat} {fresh : Bool} {e : Entry}
    (hx : (instrsOf p s.blk)[s.idx]? = some x)
    (hop : p.ops[x]? = some (.call ei (some r) fresh))
    (hcat : catalog[ei]? = some e)
    (hrecv : e.recv ≠ .none ∧ s.defs r)
    (henv_r : s.env r = .nil)
    (heffect : e.effect = .returnsSelf ∨
      e.effect = .setsSlot true ∨ e.effect = .copiesSlot ∨
      e.effect = .returnsNil)
    (hresult : e.effect = .copiesSlot → e.result = .event) :
    ∃ h' : Inv p (callNext s x (some .nil) s.heap),
      h'.R = h.R ∧ h'.ghost = h.ghost.seqExec (s.blk, s.idx) ∧
      h'.a = abstractStates p (s.blk, s.idx + 1) := by
  obtain ⟨t_r, hval_r, ht_r⟩ := h.alpha.1 r hrecv.2
  rw [henv_r] at hval_r
  have ht_point : (abstractStates p (s.blk, s.idx)).vals r t_r := by
    rwa [← h.a_eq_of_instr hx]
  have hnil_or_unknown : (abstractStates p (s.blk, s.idx)).vals r
        .nil ∨
      (abstractStates p (s.blk, s.idx)).vals r .unknown := by
    cases t_r with
    | nil => exact Or.inl ht_point
    | obj o => unfold ValToken at hval_r; cases hval_r
    | addr c => unfold ValToken at hval_r; cases hval_r
    | unknown => exact Or.inr ht_point
  have hvalsx : ∃ t, ValToken p h.R s.iv .nil t ∧
      (abstractStates p (s.blk, s.idx + 1)).vals x t := by
    rcases heffect with he | he | he | he
    · refine ⟨t_r, hval_r, ?_⟩
      apply vals_next_call hx hop hcat
      unfold callTransfer
      simp only [he, AState.setVal]
      exact ht_point
    · refine ⟨t_r, hval_r, ?_⟩
      apply vals_next_call hx hop hcat
      unfold callTransfer
      simp only [he, AState.setVal]
      exact ht_point
    · refine ⟨.nil, trivial, ?_⟩
      apply vals_next_call hx hop hcat
      unfold callTransfer
      simp only [he, AState.setVal]
      exact Or.inr (Or.inl ⟨hnil_or_unknown, hresult he, trivial⟩)
    · refine ⟨.nil, trivial, ?_⟩
      apply vals_next_call hx hop hcat
      unfold callTransfer
      simp only [he, AState.setVal]
      exact ⟨⟨t_r, ht_point⟩, trivial⟩
  refine h.step_call_heap_same hwf hshape hx hop hcat hrecv ?_ ?_ ?_
    ?_ ?_ ?_ ?_
  · intro heff o r' hr' hstrong
    cases hr'
    have htok_eq := (hstrong.2 t_r).mp ht_r
    rw [htok_eq] at hval_r
    unfold ValToken at hval_r
    cases hval_r
  · intro v hv hdefs
    rcases hv with rfl | ⟨param, arg, hlit, -⟩
    · obtain ⟨t, hval, ht⟩ := hvalsx
      exact ⟨t, by simpa using hval, ht⟩
    · rw [hop] at hlit
      cases hlit
  · intro w T hholder hw hT hdefs
    refine Or.inr ⟨fun except hsil o bobj hw' htok hval => ?_,
      fun except hsil hnotsil o hw' hval hstrong => ?_⟩ <;>
      simp only [if_true] at hw <;> rw [hw] at hw' <;> cases hw'
  · intro w T hholder hw hT hdefs
    refine Or.inr ⟨fun except hsil o bobj hw' htok hval => ?_,
      fun except hsil hnotsil o hw' hval hstrong => ?_⟩ <;>
      simp only [if_true] at hw <;> rw [hw] at hw' <;> cases hw'
  · intro T haddr hT hdefs inst path hw
    simp only [if_true] at hw
    cases hw
  · intro inst path o path' hR hpath T path₀ hT hdefs hw
    simp only [if_true] at hw
    cases hw
  · intro r' y hchain hstrong hdefs o henv
    by_cases hrx : r' = x
    · subst hrx
      simp only [if_true] at henv
      cases henv
    · rcases hdefs with ⟨-, hdefs⟩ | ⟨hcon, -⟩
      · simp only [hrx, if_false] at henv
        exact h.chainLatest r' y hchain hstrong hdefs o henv
      · exact absurd hcon hrx

/-- A chain method that returns its receiver object: the result
is the receiver's holder, and its chain origin is the
receiver's. -/
theorem Inv.step_call_returns_self {p : Prog} (hwf : p.wf = true)
    (hshape : Shape p) {s : CState} (h : Inv p s)
    {x ei r o : Nat} {fresh : Bool} {e : Entry}
    (hx : (instrsOf p s.blk)[s.idx]? = some x)
    (hop : p.ops[x]? = some (.call ei (some r) fresh))
    (hcat : catalog[ei]? = some e)
    (hrecv : e.recv ≠ .none ∧ s.defs r)
    (henv_r : s.env r = .obj o)
    (heffect : e.effect = .returnsSelf) :
    ∃ h' : Inv p (callNext s x (some (.obj o)) s.heap),
      h'.R = h.R ∧ h'.ghost = h.ghost.seqExec (s.blk, s.idx) ∧
      h'.a = abstractStates p (s.blk, s.idx + 1) := by
  have hvalsx : ∀ t, h.a.vals r t →
      (abstractStates p (s.blk, s.idx + 1)).vals x t := by
    intro t ht
    apply vals_next_call hx hop hcat
    unfold callTransfer
    simp only [heffect, AState.setVal]
    rwa [← h.a_eq_of_instr hx]
  refine h.step_call_heap_same hwf hshape hx hop hcat hrecv ?_ ?_ ?_
    ?_ ?_ ?_ ?_
  · intro heff
    rcases heff with heff | heff <;> rw [heffect] at heff <;>
      cases heff
  · intro v hv hdefs
    rcases hv with rfl | ⟨param, arg, hlit, -⟩
    · obtain ⟨t, hval, ht⟩ := h.alpha.1 r hrecv.2
      rw [henv_r] at hval
      exact ⟨t, by simpa using hval, hvalsx t ht⟩
    · rw [hop] at hlit
      cases hlit
  · intro w T hholder hw hT hdefs
    refine Or.inl ⟨h.a.vals r, ?_, fun t ht => ?_,
      h.holder_token_exists ?_⟩
    · rw [hw]
      simp only [if_true]
      rw [← henv_r]
      exact Holder.env hrecv.2 (h.defsOperandOK r hrecv.2)
    · rw [hT]
      exact hvalsx t ht
    · rw [hw]
      simp only [if_true]
      rw [← henv_r]
      exact Holder.env hrecv.2 (h.defsOperandOK r hrecv.2)
  · intro w T hholder hw hT hdefs
    refine Or.inl ⟨h.a.vals r, ?_, fun t ht => ?_,
      h.holder2_token_exists ?_⟩
    · rw [hw]
      simp only [if_true]
      rw [← henv_r]
      exact Holder2.env hrecv.2 (h.defsOperandOK r hrecv.2)
    · rw [hT]
      exact hvalsx t ht
    · rw [hw]
      simp only [if_true]
      rw [← henv_r]
      exact Holder2.env hrecv.2 (h.defsOperandOK r hrecv.2)
  · intro T haddr hT hdefs inst path hw
    simp only [if_true] at hw
    cases hw
  · intro inst path o' path' hR hpath T path₀ hT hdefs hw
    simp only [if_true] at hw
    cases hw
  · intro r' y hchain hstrong hdefs o' henv
    by_cases hrx : r' = x
    · subst hrx
      simp only [if_true] at henv
      cases henv
      exact h.chainLatest r y
        (chainOrigin_call_back hop hcat (Or.inl heffect) hchain)
        hstrong hrecv.2 o henv_r
    · rcases hdefs with ⟨-, hdefs⟩ | ⟨hcon, -⟩
      · simp only [hrx, if_false] at henv
        exact h.chainLatest r' y hchain hstrong hdefs o' henv
      · exact absurd hcon hrx

/-- An unrelated call with a result: the result holds the
unknown token, which is silent for no exception and is no
address, and a cell reading goes through the unknown-token
alternative. -/
theorem Inv.step_call_unrelated {p : Prog} (hwf : p.wf = true)
    (hshape : Shape p) {s : CState} (h : Inv p s)
    {x ei : Nat} {recv : Option Nat} {fresh : Bool} {e : Entry}
    {v : CVal}
    (hx : (instrsOf p s.blk)[s.idx]? = some x)
    (hop : p.ops[x]? = some (.call ei recv fresh))
    (hcat : catalog[ei]? = some e)
    (hrecv : match recv with
      | none => e.recv = .none
      | some r => e.recv ≠ .none ∧ s.defs r)
    (heffect : e.effect = .unrelated)
    (hresult : e.result ≠ .none) :
    ∃ h' : Inv p (callNext s x (some v) s.heap),
      h'.R = h.R ∧ h'.ghost = h.ghost.seqExec (s.blk, s.idx) ∧
      h'.a = abstractStates p (s.blk, s.idx + 1) := by
  have hmk : makesObject e = false := by
    unfold makesObject
    simp only [heffect]
  have hunknownvals : (abstractStates p (s.blk, s.idx + 1)).vals x
      .unknown := by
    apply vals_next_call hx hop hcat
    unfold callTransfer
    cases recv with
    | none =>
      simp only [hrecv, hmk, Bool.false_eq_true, if_false, hresult,
        AState.setVal]
      trivial
    | some r =>
      simp only [heffect, hresult, if_false, AState.setVal]
      obtain ⟨t, -, ht⟩ := h.alpha.1 r hrecv.2
      refine ⟨⟨t, ?_⟩, trivial⟩
      rwa [← h.a_eq_of_instr hx]
  refine h.step_call_heap_same hwf hshape hx hop hcat hrecv ?_ ?_ ?_
    ?_ ?_ ?_ ?_
  · intro heff
    rcases heff with heff | heff <;> rw [heffect] at heff <;>
      cases heff
  · intro v' hv hdefs
    rcases hv with rfl | ⟨param, arg, hlit, -⟩
    · refine ⟨.unknown, ?_, hunknownvals⟩
      simp only [if_true]
      cases v <;> trivial
    · rw [hop] at hlit
      cases hlit
  · intro w T hholder hw hT hdefs
    refine Or.inr ⟨fun except hsil o bobj hw' htok hval => ?_,
      fun except hsil hnotsil o hw' hval hstrong => ?_⟩ <;>
      rw [hT] at hsil
    · rcases hsil .unknown hunknownvals with hcon | hsil
      · cases hcon
      · cases hsil
    · rcases hsil .unknown hunknownvals with hcon | hsil
      · cases hcon
      · cases hsil
  · intro w T hholder hw hT hdefs
    refine Or.inr ⟨fun except hsil o bobj hw' htok hval => ?_,
      fun except hsil hnotsil o hw' hval hstrong => ?_⟩ <;>
      rw [hT] at hsil
    · rcases hsil .unknown hunknownvals with hcon | hsil
      · cases hcon
      · cases hsil
    · rcases hsil .unknown hunknownvals with hcon | hsil
      · cases hcon
      · cases hsil
  · intro T haddr hT hdefs inst path hw
    rw [hT] at haddr
    obtain ⟨c, hcon⟩ := haddr .unknown hunknownvals
    cases hcon
  · intro inst path o path' hR hpath T path₀ hT hdefs hw
    refine Or.inr ⟨?_, ?_, ?_⟩
    · rw [hT]
      exact hunknownvals
    · intro v' hcell
      obtain ⟨hsome, -⟩ := h.alphaCellsToken inst path o path' hR
        hpath
      obtain ⟨t, ht, ha⟩ := hsome v' hcell
      exact ⟨t, ht, Or.inl (h.cells_next_call hx hop hcat
        (by cases recv with
          | none => exact Or.inr hrecv
          | some r => exact Or.inl (by simp)) ha)⟩
    · intro hcell
      obtain ⟨-, hnone⟩ := h.alphaCellsToken inst path o path' hR
        hpath
      rcases hnone hcell with ha | ha
      · exact Or.inl (h.cells_next_call hx hop hcat
          (by cases recv with
            | none => exact Or.inr hrecv
            | some r => exact Or.inl (by simp)) ha)
      · exact Or.inr (Or.inl (h.cells_next_call hx hop hcat
          (by cases recv with
            | none => exact Or.inr hrecv
            | some r => exact Or.inl (by simp)) ha))
  · intro r y hchain hstrong hdefs o henv
    by_cases hrx : r = x
    · subst hrx
      have hback : e.effect ≠ .returnsSelf ∧
          e.effect ≠ .setsSlot true := by
        constructor <;> intro hcon <;> rw [heffect] at hcon <;>
          cases hcon
      rw [chainOrigin_call_none hop hcat hmk hback] at hchain
      cases hchain
    · rcases hdefs with ⟨-, hdefs⟩ | ⟨hcon, -⟩
      · simp only [hrx, if_false] at henv
        exact h.chainLatest r y hchain hstrong hdefs o henv
      · exact absurd hcon hrx


end Abstract

end ZerologLintCtx
