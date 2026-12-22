import ZerologLintCtx.Tracer

/-!
# A run of the program owes the graph what `Prov` asks

Each step of a run (`Prog.step`) defines entries, and each entry fits the
graph of `Tracer.lean`: a source of `yes` gives a value that is fine
(`Value.entails_source`), a call that the tracer follows to its receiver
gives a value that is fine when the receiver's is (`Value.entails_receiver`),
and a Phi gives the value of the edge its block was entered by, defined
before it. `Prov.sound_top` then says what a silent terminator is worth.
-/

namespace ZerologLintCtx

open Verdict

/-- A value that a node of the graph stands for is fine: nil, or it has a
context the node's trace state counts. -/
def okAt (n : Nat) (v : Val) : Prop := v.ok (stateOf n).accepts

/-- What an entry owes the graph of `p`. -/
abbrev Prog.Fits (p : Prog) (log : Log Val) (e : Nat × Val) : Prop :=
  _root_.ZerologLintCtx.Fits p.graph owner okAt log e

/-! ## The node of each kind of instruction -/

theorem nodeOf_unknown {p : Prog} {n : Nat} (h : p.ops[owner n]? = some .unknown) :
    nodeOf p n = .leaf no := by
  simp [nodeOf, nodeOfG, nodeOfT, h]

theorem nodeOf_nilConst {p : Prog} {n : Nat} (h : p.ops[owner n]? = some .nilConst) :
    nodeOf p n = if n % 2 == 1 then .leaf neutral
      else if (stateOf n).typ = .event then .leaf yes else .leaf no := by
  simp [nodeOf, nodeOfG, nodeOfT, h, Guards.real]

/-- What a node of a call of `e` can be: a call that returns nil, which logs
nothing, or one that sets the context. -/
theorem nodeOf_call_yes {p : Prog} {n ei : Nat} {recv : Option Nat} {fresh : Bool} {e : Entry}
    (hop : p.ops[owner n]? = some (.call ei recv fresh)) (hcat : catalog[ei]? = some e)
    (h : nodeOf p n = .leaf yes) :
    e.effect = .returnsNil ∨ (stateOf n ∈ TraceState.states ∧ e.result = (stateOf n).typ ∧
      (stateOf n).setsCtx e.expected = true ∧ fresh = false) := by
  unfold nodeOf nodeOfG nodeOfT at h
  simp only [Guards.real, ↓reduceIte, hop, hcat] at h
  split at h
  · split at h <;> simp at h
  split at h
  · rename_i hn
    exact Or.inl hn.2.1
  right
  split at h
  · rename_i hg
    split at h
    · rename_i hs
      have hf : Verdict.ofBool (!fresh) = yes := by simpa using h
      cases fresh <;> simp_all [Verdict.ofBool]
    · split at h <;> simp_all
  · simp at h

theorem nodeOf_call_phi {p : Prog} {n ei : Nat} {recv : Option Nat} {fresh : Bool} {e : Entry}
    {cs : List Nat} (hop : p.ops[owner n]? = some (.call ei recv fresh))
    (hcat : catalog[ei]? = some e) (h : nodeOf p n = .phi cs) :
    stateOf n ∈ TraceState.states ∧ e.result = (stateOf n).typ ∧
      (stateOf n).setsCtx e.expected = false ∧
      ∃ st' r, (stateOf n).receiverState e.expected = some st' ∧ recv = some r ∧
        cs = [nodeId r st' false] := by
  unfold nodeOf nodeOfG nodeOfT at h
  simp only [Guards.real, ↓reduceIte, hop, hcat] at h
  split at h
  · split at h <;> simp at h
  split at h
  · simp at h
  split at h
  · rename_i hg
    split at h
    · simp at h
    · rename_i hs
      split at h
      · rename_i st' r hr
        simp only [Node.phi.injEq] at h
        exact ⟨hg.1, hg.2, by simpa using hs, st', r, hr, rfl, h.symm⟩
      · simp at h
  · simp at h

/-- A call is never an `alt`, and it is `neutral` only as a source that
returns `nil`, `Event.Discard`. -/
theorem nodeOf_call_ne {p : Prog} {n ei : Nat} {recv : Option Nat} {fresh : Bool} {e : Entry}
    (hop : p.ops[owner n]? = some (.call ei recv fresh)) (hcat : catalog[ei]? = some e) :
    (∀ cs, nodeOf p n ≠ .alt cs) ∧ (nodeOf p n = .leaf neutral → e.effect = .returnsNil) := by
  unfold nodeOf nodeOfG nodeOfT
  simp only [Guards.real, ↓reduceIte, hop, hcat]
  refine ⟨fun cs => ?_, fun h => ?_⟩
  · split
    · split <;> simp
    split
    · simp
    split
    · split
      · cases fresh <;> simp [Verdict.ofBool]
      · split <;> simp
    · simp
  · split at h
    · split at h
      · assumption
      · simp at h
    split at h
    · simp at h
    split at h
    · split at h
      · cases fresh <;> simp [Verdict.ofBool] at h
      · split at h <;> simp at h
    · simp at h

theorem nodeOf_phi_phi {p : Prog} {n : Nat} {edges cs : List Nat}
    (hop : p.ops[owner n]? = some (.phi edges)) (h : nodeOf p n = .phi cs) :
    cs = edges.map fun c => p.edgeNode c (stateOf n) := by
  unfold nodeOf nodeOfG nodeOfT at h
  simp only [Guards.real, ↓reduceIte, hop] at h
  split at h
  · simp only [Node.phi.injEq] at h
    exact h.symm
  · simp at h

theorem nodeOf_phi_ne {p : Prog} {n : Nat} {edges : List Nat}
    (hop : p.ops[owner n]? = some (.phi edges)) :
    (∀ cs, nodeOf p n ≠ .alt cs) ∧ (∀ v, nodeOf p n ≠ .leaf v ∨ v = no) := by
  unfold nodeOf nodeOfG nodeOfT
  simp only [Guards.real, ↓reduceIte, hop]
  refine ⟨fun cs => ?_, fun v => ?_⟩
  · split <;> simp
  · split
    · left; simp
    · by_cases hv : v = no
      · exact Or.inr hv
      · exact Or.inl (fun h => hv (Node.leaf.inj h).symm)

/-- The entries that a call of `e` leaves, on the value `r` its receiver
has, fit the graph. The call may leave none. -/
theorem call_fits (p : Prog) {x ei : Nat} {recv : Option Nat} {fresh : Bool} {e : Entry}
    (hop : p.ops[x]? = some (.call ei recv fresh)) (hcat : catalog[ei]? = some e)
    (log : Log Val) (r : Val)
    (hr : recvVal log recv = some r)
    (new : Log Val)
    (hnew : (∃ w, e.results fresh r = some w ∧ new = [(x, w)]) ∨
      (e.results fresh r = none ∧ (new = [] ∨ ∃ v, new = [(x, v)]))) :
    ∀ ent ∈ new, p.Fits log ent := by
  intro ent hent
  have hent' : ent.1 = x := by
    rcases hnew with ⟨w, _, rfl⟩ | ⟨_, rfl | ⟨v, rfl⟩⟩ <;> simp_all
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- a source of yes
    intro n hn hnode
    rw [Prog.graph_node] at hnode
    have hop' : p.ops[owner n]? = some (.call ei recv fresh) := by rw [hn, hent']; exact hop
    rcases nodeOf_call_yes hop' hcat hnode with heff | ⟨hst, hres, hset, hfresh⟩
    · -- a call that returns nil, which is fine
      have hw : e.results fresh r = some .nil := by simp [Entry.results, heff]
      rcases hnew with ⟨w', hw', hnew'⟩ | ⟨hnone, _⟩
      · subst hnew'
        simp only [List.mem_singleton] at hent
        subst hent
        rw [hw] at hw'
        cases hw'
        simp [okAt, Val.ok]
      · rw [hw] at hnone; cases hnone
    subst hfresh
    obtain ⟨w, hw, hok⟩ := entails_source e (List.mem_of_getElem? hcat) (stateOf n) hst hres hset r
      (Val.mem_all r)
    rcases hnew with ⟨w', hw', hnew'⟩ | ⟨hnone, _⟩
    · subst hnew'
      simp only [List.mem_singleton] at hent
      subst hent
      simp only [okAt]
      rw [hw] at hw'
      cases hw'
      exact hok
    · rw [hw] at hnone; cases hnone
  · intro n hn hnode
    rw [Prog.graph_node] at hnode
    have hop' : p.ops[owner n]? = some (.call ei recv fresh) := by rw [hn, hent']; exact hop
    -- a call that returns nil, which is fine
    have heff := (nodeOf_call_ne hop' hcat).2 hnode
    have hw : e.results fresh r = some .nil := by simp [Entry.results, heff]
    rcases hnew with ⟨w', hw', hnew'⟩ | ⟨hnone, _⟩
    · subst hnew'
      simp only [List.mem_singleton] at hent
      subst hent
      rw [hw] at hw'
      cases hw'
      simp [okAt, Val.ok]
    · rw [hw] at hnone; cases hnone
  · -- the node of the receiver
    intro n cs hn hnode
    rw [Prog.graph_node] at hnode
    have hop' : p.ops[owner n]? = some (.call ei recv fresh) := by rw [hn, hent']; exact hop
    obtain ⟨hst, hres, hset, st', r0, hrs, hrecv, rfl⟩ := nodeOf_call_phi hop' hcat hnode
    subst hrecv
    have hlk : lookup log r0 = some r := by simpa [recvVal] using hr
    obtain ⟨j, hj⟩ := lookup_spec hlk
    have hjl : j < log.length := (List.getElem?_eq_some_iff.1 hj).1
    have hsome := results_some e (List.mem_of_getElem? hcat) (stateOf n) hst hres (Or.inr (by simp [hrs])) fresh r
      (Val.mem_all r)
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hsome
    refine ⟨nodeId r0 st' false, by simp, j, hjl, r, ?_, ?_⟩
    · rw [owner_nodeId]; exact hj
    · intro hok
      have hok' : r.ok st'.accepts := by
        simpa [okAt, stateOf_nodeId] using hok
      obtain ⟨w2, hw2, hok2⟩ := entails_receiver e (List.mem_of_getElem? hcat) (stateOf n) hst hres hset
        st' hrs fresh r (Val.mem_all r) hok'
      rcases hnew with ⟨w', hw', hnew'⟩ | ⟨hnone, _⟩
      · subst hnew'
        simp only [List.mem_singleton] at hent
        subst hent
        rw [hw2] at hw'
        cases hw'
        exact hok2
      · rw [hw2] at hnone; cases hnone
  · intro n cs hn hnode
    rw [Prog.graph_node] at hnode
    have hop' : p.ops[owner n]? = some (.call ei recv fresh) := by rw [hn, hent']; exact hop
    exact absurd hnode ((nodeOf_call_ne hop' hcat).1 cs)

/-- The parameter of a func literal is a Phi of its arguments, or no source. -/
theorem nodeOf_litParam {p : Prog} {n : Nat} {args : List Nat}
    (hop : p.ops[owner n]? = some (.litParam args)) :
    (∀ w, nodeOf p n = .leaf w → w = no) ∧
    (∀ cs, nodeOf p n = .phi cs → cs = args.map fun a => nodeId a (stateOf n) false) ∧
    (∀ cs, nodeOf p n ≠ .alt cs) := by
  unfold nodeOf nodeOfG nodeOfT
  simp only [Guards.real, ↓reduceIte, hop]
  refine ⟨fun w h => ?_, fun cs h => ?_, fun cs => ?_⟩
  · split at h
    · simp at h
    · simp only [Node.leaf.injEq] at h; exact h.symm
  · split at h
    · simp only [Node.phi.injEq] at h; exact h.symm
    · simp at h
  · split <;> simp

/-- The call of a func literal is a Phi of the argument it passes, or no
source. -/
theorem nodeOf_litCall {p : Prog} {n param arg : Nat}
    (hop : p.ops[owner n]? = some (.litCall param arg)) :
    (∀ w, nodeOf p n = .leaf w → w = no) ∧
    (∀ cs, nodeOf p n = .phi cs → cs = [nodeId arg (stateOf n) false]) ∧
    (∀ cs, nodeOf p n ≠ .alt cs) := by
  unfold nodeOf nodeOfG nodeOfT
  simp only [Guards.real, ↓reduceIte, hop]
  refine ⟨fun w h => ?_, fun cs h => ?_, fun cs => ?_⟩
  · split at h
    · simp at h
    · simp only [Node.leaf.injEq] at h; exact h.symm
  · split at h
    · simp only [Node.phi.injEq] at h; exact h.symm
    · simp at h
  · split <;> simp

/-- What a func literal call leaves: its parameter bound to what it is passed,
then its result. Each fits the graph as it stands then. -/
theorem litCall_prov (p : Prog) {x param arg : Nat} {args : List Nat} {log : Log Val} {v : Val}
    (hop : p.ops[x]? = some (.litCall param arg)) (hpar : p.ops[param]? = some (.litParam args))
    (harg : arg ∈ args) (hlk : lookup log arg = some v)
    (hP : Prov p.graph owner okAt log) :
    Prov p.graph owner okAt (log ++ [(param, v), (x, v)]) := by
  obtain ⟨j, hj⟩ := lookup_spec hlk
  have hjl : j < log.length := (List.getElem?_eq_some_iff.1 hj).1
  have h1 : Prov p.graph owner okAt (log ++ [(param, v)]) := by
    refine hP.append ?_
    intro e he
    simp only [List.mem_singleton] at he
    subst he
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro n hn hy
      rw [Prog.graph_node] at hy
      have := (nodeOf_litParam (p := p) (n := n) (by rw [hn]; exact hpar)).1 yes hy
      cases this
    · intro n hn hy
      rw [Prog.graph_node] at hy
      have := (nodeOf_litParam (p := p) (n := n) (by rw [hn]; exact hpar)).1 neutral hy
      cases this
    · intro n cs hn hy
      rw [Prog.graph_node] at hy
      have hcs := (nodeOf_litParam (p := p) (n := n) (by rw [hn]; exact hpar)).2.1 cs hy
      refine ⟨nodeId arg (stateOf n) false, by rw [hcs]; exact List.mem_map.2 ⟨arg, harg, rfl⟩,
        j, hjl, v, by rw [owner_nodeId]; exact hj, ?_⟩
      intro hok
      simpa [okAt, stateOf_nodeId] using hok
    · intro n cs hn hy
      rw [Prog.graph_node] at hy
      exact absurd hy ((nodeOf_litParam (p := p) (n := n) (by rw [hn]; exact hpar)).2.2 cs)
  have hlen : (log ++ [(param, v)]).length = log.length + 1 := by simp
  have hold : (log ++ [(param, v)])[j]? = some (arg, v) := by
    rw [List.getElem?_append_left hjl]; exact hj
  have h2 : Prov p.graph owner okAt (log ++ [(param, v)] ++ [(x, v)]) := by
    refine h1.append ?_
    intro e he
    simp only [List.mem_singleton] at he
    subst he
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro n hn hy
      rw [Prog.graph_node] at hy
      have := (nodeOf_litCall (p := p) (n := n) (by rw [hn]; exact hop)).1 yes hy
      cases this
    · intro n hn hy
      rw [Prog.graph_node] at hy
      have := (nodeOf_litCall (p := p) (n := n) (by rw [hn]; exact hop)).1 neutral hy
      cases this
    · intro n cs hn hy
      rw [Prog.graph_node] at hy
      have hcs := (nodeOf_litCall (p := p) (n := n) (by rw [hn]; exact hop)).2.1 cs hy
      subst hcs
      refine ⟨nodeId arg (stateOf n) false, by simp, j, by omega, v, ?_, ?_⟩
      · rw [owner_nodeId]; exact hold
      · intro hok
        simpa [okAt, stateOf_nodeId] using hok
    · intro n cs hn hy
      rw [Prog.graph_node] at hy
      exact absurd hy ((nodeOf_litCall (p := p) (n := n) (by rw [hn]; exact hop)).2.2 cs)
  simpa using h2

/-- An instruction that is not the call of a func literal leaves entries that
fit the graph. -/
theorem exec_fits (p : Prog) (x : Nat) (log log' : Log Val)
    (hnl : ∀ param arg, p.ops[x]? ≠ some (.litCall param arg)) (h : log' ∈ p.exec x log) :
    ∃ new : Log Val, log' = log ++ new ∧ ∀ e ∈ new, p.Fits log e := by
  unfold Prog.exec at h
  cases hop : p.ops[x]? with
  | none => simp [hop] at h
  | some op =>
    simp only [hop] at h
    cases op with
    | phi edges => simp at h
    | litParam args => simp at h
    | root _ => simp at h
    | fieldAddr _ _ => simp at h
    | indexAddr _ _ => simp at h
    | store _ _ => simp at h
    | load _ => simp at h
    | callFn _ => simp at h
    | deferFn _ => simp at h
    | mkClosure _ =>
      simp only [List.mem_singleton] at h
      exact ⟨[], by simp [h], by simp⟩
    | litCall param arg => exact absurd hop (hnl param arg)
    | unknown =>
      simp only [List.mem_map] at h
      obtain ⟨v, _, rfl⟩ := h
      refine ⟨[(x, v)], rfl, ?_⟩
      intro e he
      simp only [List.mem_singleton] at he
      subst he
      have hnode : ∀ n, owner n = x → p.graph.node n = .leaf no := fun n hn => by
        rw [Prog.graph_node]
        exact nodeOf_unknown (by rw [hn]; exact hop)
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro n <;> intros <;> simp_all
    | nilConst =>
      simp only [List.mem_singleton] at h
      subst h
      refine ⟨[(x, .nil)], rfl, ?_⟩
      intro e he
      simp only [List.mem_singleton] at he
      subst he
      have hnode : ∀ n, owner n = x → p.graph.node n = (if n % 2 == 1 then .leaf neutral
          else if (stateOf n).typ = .event then .leaf yes else .leaf no) :=
        fun n hn => by
          rw [Prog.graph_node]
          exact nodeOf_nilConst (by rw [hn]; exact hop)
      -- a nil event is fine, whatever its node
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro n hn _
        simp [okAt, Val.ok]
      · intro n hn _
        simp [okAt, Val.ok]
      · intro n cs hn hy
        rw [hnode n hn] at hy
        split at hy
        · simp at hy
        · split at hy <;> simp at hy
      · intro n cs hn hy
        rw [hnode n hn] at hy
        split at hy
        · simp at hy
        · split at hy <;> simp at hy
    | call ei recv fresh =>
      dsimp only at h
      split at h
      · simp at h
      · rename_i e hcat
        split at h
        · simp at h
        · rename_i r hrv
          split at h
          · rename_i w hres
            simp only [List.mem_singleton] at h
            subst h
            exact ⟨[(x, w)], rfl, call_fits p hop hcat log r hrv _ (Or.inl ⟨w, hres, rfl⟩)⟩
          · rename_i hres
            split at h
            · simp only [List.mem_singleton] at h
              exact ⟨[], by simp [h], call_fits p hop hcat log r hrv _ (Or.inr ⟨hres, Or.inl rfl⟩)⟩
            · simp only [List.mem_map] at h
              obtain ⟨v, _, rfl⟩ := h
              exact ⟨[(x, v)], rfl, call_fits p hop hcat log r hrv _ (Or.inr ⟨hres, Or.inr ⟨v, rfl⟩⟩)⟩

/-- The Phis at the top of a block leave entries that fit the graph. -/
theorem phiEntries_fit (p : Prog) (b : Block) (prev : Nat) (log : Log Val) :
    ∀ e ∈ p.phiEntries b prev log, p.Fits log e := by
  intro e he
  unfold Prog.phiEntries at he
  obtain ⟨x, _, hx⟩ := List.mem_filterMap.1 he
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 hx
  unfold Prog.phiVal at hv
  cases hop : p.ops[x]? with
  | none => simp [hop] at hv
  | some op =>
    simp only [hop] at hv
    cases op with
    | unknown => simp at hv
    | nilConst => simp at hv
    | call _ _ _ => simp at hv
    | litParam _ => simp at hv
    | litCall _ _ => simp at hv
    | root _ => simp at hv
    | fieldAddr _ _ => simp at hv
    | indexAddr _ _ => simp at hv
    | store _ _ => simp at hv
    | load _ => simp at hv
    | callFn _ => simp at hv
    | deferFn _ => simp at hv
    | mkClosure _ => simp at hv
    | phi edges =>
      simp only at hv
      cases hed : edges[b.preds.idxOf prev]? with
      | none => simp [hed] at hv
      | some c0 =>
        simp only [hed] at hv
        obtain ⟨j, hj⟩ := lookup_spec hv
        have hjl : j < log.length := (List.getElem?_eq_some_iff.1 hj).1
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro n hn hy
          rw [Prog.graph_node] at hy
          rcases (nodeOf_phi_ne (p := p) (n := n) (by rw [hn]; exact hop)).2 yes with h | h
          · exact absurd hy h
          · cases h
        · intro n hn hy
          rw [Prog.graph_node] at hy
          rcases (nodeOf_phi_ne (p := p) (n := n) (by rw [hn]; exact hop)).2 neutral with h | h
          · exact absurd hy h
          · cases h
        · intro n cs hn hy
          rw [Prog.graph_node] at hy
          have hcs := nodeOf_phi_phi (by rw [hn]; exact hop) hy
          refine ⟨p.edgeNode c0 (stateOf n), by rw [hcs]; exact List.mem_map.2 ⟨c0, List.mem_of_getElem? hed, rfl⟩,
            j, hjl, v, ?_, ?_⟩
          · rw [Prog.edgeNode, Prog.edgeNodeG, owner_nodeId]; exact hj
          · intro hok
            simpa [okAt, Prog.edgeNode, Prog.edgeNodeG, Guards.real, stateOf_nodeId] using hok
        · intro n cs hn hy
          rw [Prog.graph_node] at hy
          exact absurd hy ((nodeOf_phi_ne (p := p) (n := n) (by rw [hn]; exact hop)).1 cs)

theorem Prog.wf_core {p : Prog} (h : p.wf = true) : p.wfCore = true := by
  unfold Prog.wf at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.1

theorem Prog.wf_mem {p : Prog} (h : p.wf = true) : p.wfMem = true := by
  unfold Prog.wf at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.2

theorem Prog.wf_clo {p : Prog} (h : p.wf = true) : p.wfClo = true := by
  unfold Prog.wf at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.2

theorem Prog.wf_esc {p : Prog} (h : p.wf = true) : p.wfEsc = true := by
  unfold Prog.wf at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.2

theorem Prog.wf_loop {p : Prog} (h : p.wf = true) : p.wfLoop = true := by
  unfold Prog.wf at h
  simp only [Bool.and_eq_true] at h
  exact h.1.2

/-- The func literals of a well formed program bind the parameter that their
calls pass arguments for. -/
theorem Prog.wf_lit {p : Prog} (h : p.wf = true) {x param arg : Nat}
    (hop : p.ops[x]? = some (.litCall param arg)) :
    ∃ args, p.ops[param]? = some (.litParam args) ∧ arg ∈ args := by
  have hmem : Op.litCall param arg ∈ p.ops := List.mem_of_getElem? hop
  have h := Prog.wf_core h
  unfold Prog.wfCore at h
  simp only [Bool.and_eq_true] at h
  have hall := (List.all_eq_true.1 h.1.1.2) _ hmem
  simp only at hall
  cases hp : p.ops[param]? with
  | none => simp [hp] at hall
  | some op =>
    cases op <;> simp [hp] at hall
    rename_i args
    exact ⟨args, rfl, hall.2⟩

/-- An instruction leaves a log that is `Prov`, when the program is well formed. -/
theorem exec_prov {p : Prog} (hwf : p.wf = true) (x : Nat) {log log' : Log Val}
    (hP : Prov p.graph owner okAt log) (h : log' ∈ p.exec x log) :
    Prov p.graph owner okAt log' := by
  by_cases hl : ∃ param arg, p.ops[x]? = some (.litCall param arg)
  · obtain ⟨param, arg, hop⟩ := hl
    obtain ⟨args, hpar, harg⟩ := Prog.wf_lit hwf hop
    unfold Prog.exec at h
    simp only [hop] at h
    split at h
    · rename_i v hlk
      simp only [List.mem_singleton] at h
      subst h
      exact litCall_prov p hop hpar harg hlk hP
    · simp at h
  · have hnl : ∀ param arg, p.ops[x]? ≠ some (.litCall param arg) :=
      fun param arg hh => hl ⟨param, arg, hh⟩
    obtain ⟨new, rfl, hnew⟩ := exec_fits p x log log' hnl h
    exact hP.append hnew

end ZerologLintCtx
