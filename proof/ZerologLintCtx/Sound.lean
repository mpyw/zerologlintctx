import ZerologLintCtx.Cycle

/-!
# The trace is sound, whatever the loops and the merges

`Cycle.lean` says what the trace answers for a graph of sources and `all`
merges. This file says what the answer is worth: a node the trace does not
answer `no` for has, at each run of the program, a value that is fine. It
needs no hypothesis on the merges, so it holds when the graph has a `some`
(`alt`) on a cycle, which `Cycle.alt_cycle_entry_matters` shows the answer
is not a function of the sources for.

A run is a log of definitions, in the order they ran: the entry `(x, v)` is
the value `v` that the instruction `x` gave, and `owner n` is the `x` that
the node `n` of the graph stands for. The program decides what is fine
(`ok n v`), and `Prov` is what a run owes the graph:

* a source of `yes` gives a value that is fine, and so does a source of
  `neutral` (a nil event);
* a Phi gives the value of one of its edges, defined earlier in the log, and
  when that is fine, so is the Phi's;
* an `alt` is found in several ways, each of which gives its value, defined
  earlier in the log.

`Prov.sound` is the claim: with nothing in progress, a trace that is not
`no` is a value that is fine. A node in progress is `neutral` in the trace
because its earlier values are fine: that is the hypothesis the induction
on the log carries, and it is why a loop's back edge needs no source of its
own.
-/

namespace ZerologLintCtx

open Verdict

/-- A log of definitions, earliest first. -/
abbrev Log (α : Type) := List (Nat × α)

/-- What a run owes the graph `g`. -/
structure Prov {α : Type} (g : Graph) (owner : Nat → Nat) (ok : Nat → α → Prop)
    (log : Log α) : Prop where
  /-- A source of `yes` gives a value that is fine. -/
  leaf_yes : ∀ (k n : Nat) (v : α), log[k]? = some (owner n, v) → g.node n = Node.leaf yes → ok n v
  /-- A source of `neutral` does too: it gives nothing that has no context. -/
  leaf_neutral : ∀ (k n : Nat) (v : α), log[k]? = some (owner n, v) → g.node n = Node.leaf neutral → ok n v
  /-- A Phi takes the value of one of its edges, defined before it. -/
  phi_edge : ∀ (k n : Nat) (v : α) (cs : List Nat), log[k]? = some (owner n, v) → g.node n = Node.phi cs →
    ∃ c ∈ cs, ∃ j, j < k ∧ ∃ w, log[j]? = some (owner c, w) ∧ (ok c w → ok n v)
  /-- An `alt` is one value, and each way to find it gives it. -/
  alt_ways : ∀ (k n : Nat) (v : α) (cs : List Nat), log[k]? = some (owner n, v) → g.node n = Node.alt cs →
    cs ≠ [] ∧ ∀ c ∈ cs, ∃ j, j < k ∧ ∃ w, log[j]? = some (owner c, w) ∧ (ok c w → ok n v)

/-- What an entry `e` that is defined after `log` owes the graph: `Prov` for
its place at the end of the log. -/
def Fits {α : Type} (g : Graph) (owner : Nat → Nat) (ok : Nat → α → Prop) (log : Log α)
    (e : Nat × α) : Prop :=
  (∀ n : Nat, owner n = e.1 → g.node n = Node.leaf yes → ok n e.2) ∧
  (∀ n : Nat, owner n = e.1 → g.node n = Node.leaf neutral → ok n e.2) ∧
  (∀ (n : Nat) (cs : List Nat), owner n = e.1 → g.node n = Node.phi cs →
    ∃ c ∈ cs, ∃ j, j < log.length ∧ ∃ w, log[j]? = some (owner c, w) ∧ (ok c w → ok n e.2)) ∧
  (∀ (n : Nat) (cs : List Nat), owner n = e.1 → g.node n = Node.alt cs →
    cs ≠ [] ∧ ∀ c ∈ cs, ∃ j, j < log.length ∧ ∃ w, log[j]? = some (owner c, w) ∧
      (ok c w → ok n e.2))

/-- A run that goes on keeps what it owes: each entry that it defines owes
the graph what it owes at the end of the log before it, so entries defined
together may not be read by each other. -/
theorem Prov.append {α : Type} {g : Graph} {owner : Nat → Nat} {ok : Nat → α → Prop}
    {log new : Log α} (hP : Prov g owner ok log) (hn : ∀ e ∈ new, Fits g owner ok log e) :
    Prov g owner ok (log ++ new) := by
  -- an entry of the new part, or one of the old log
  have cases : ∀ (k : Nat) (e : Nat × α), (log ++ new)[k]? = some e →
      (k < log.length ∧ log[k]? = some e) ∨ (e ∈ new ∧ log.length ≤ k) := by
    intro k e hk
    by_cases h : k < log.length
    · rw [List.getElem?_append_left h] at hk
      exact Or.inl ⟨h, hk⟩
    · rw [List.getElem?_append_right (by omega)] at hk
      exact Or.inr ⟨List.mem_of_getElem? hk, by omega⟩
  have old : ∀ j, j < log.length → (log ++ new)[j]? = log[j]? := fun j hj =>
    List.getElem?_append_left hj
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k n v hk hn'
    rcases cases k _ hk with ⟨_, hk⟩ | ⟨he, _⟩
    · exact hP.leaf_yes k n v hk hn'
    · exact (hn _ he).1 n rfl hn'
  · intro k n v hk hn'
    rcases cases k _ hk with ⟨_, hk⟩ | ⟨he, _⟩
    · exact hP.leaf_neutral k n v hk hn'
    · exact (hn _ he).2.1 n rfl hn'
  · intro k n v cs hk hn'
    rcases cases k _ hk with ⟨hlt, hk⟩ | ⟨he, hle⟩
    · obtain ⟨c, hc, j, hj, w, hw, himp⟩ := hP.phi_edge k n v cs hk hn'
      exact ⟨c, hc, j, hj, w, by rw [old j (by omega)]; exact hw, himp⟩
    · obtain ⟨c, hc, j, hj, w, hw, himp⟩ := (hn _ he).2.2.1 n cs rfl hn'
      exact ⟨c, hc, j, by omega, w, by rw [old j hj]; exact hw, himp⟩
  · intro k n v cs hk hn'
    rcases cases k _ hk with ⟨hlt, hk⟩ | ⟨he, hle⟩
    · obtain ⟨hcs, hall⟩ := hP.alt_ways k n v cs hk hn'
      refine ⟨hcs, fun c hc => ?_⟩
      obtain ⟨j, hj, w, hw, himp⟩ := hall c hc
      exact ⟨j, hj, w, by rw [old j (by omega)]; exact hw, himp⟩
    · obtain ⟨hcs, hall⟩ := (hn _ he).2.2.2 n cs rfl hn'
      refine ⟨hcs, fun c hc => ?_⟩
      obtain ⟨j, hj, w, hw, himp⟩ := hall c hc
      exact ⟨j, by omega, w, by rw [old j hj]; exact hw, himp⟩

theorem trace_leaf_of_not_mem {g : Graph} {x : Nat} {w : Verdict} (f : Nat) {S : List Nat}
    (hx : x ∉ S) (hn : g.node x = Node.leaf w) : trace g f S x = w := by
  cases f <;> simp [trace, hx, hn]

/-- With a Phi or an `alt` not in progress, and fuel left, the trace is the
merge of its edges' traces. -/
theorem free_pos {g : Graph} {x : Nat} {S : List Nat} {f : Nat} {v : Node}
    (hx : x ∉ S) (hn : g.node x = v) (hv : ∀ w, v ≠ Node.leaf w)
    (hf : free S g.length ≤ f) : ∃ f', f = f' + 1 ∧ free (x :: S) g.length ≤ f' := by
  have hlt := node_lt hn hv
  have := free_cons_lt hlt hx
  cases f with
  | zero => omega
  | succ f' => exact ⟨f', rfl, by omega⟩

/-- A run whose log is `Prov` has a fine value at each node that the trace
does not answer `no` for. `S` is the nodes in progress, whose earlier values
the induction on the log has already shown fine. -/
theorem Prov.sound {α : Type} {g : Graph} {owner : Nat → Nat} {ok : Nat → α → Prop}
    {log : Log α} (hP : Prov g owner ok log) :
    ∀ (k n : Nat) (S : List Nat) (f : Nat) (v : α), log[k]? = some (owner n, v) → n ∉ S →
      free S g.length ≤ f →
      (∀ z ∈ S, ∀ j, j < k → ∀ w, log[j]? = some (owner z, w) → ok z w) →
      trace g f S n ≠ no → ok n v := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro n S f v hk hn hf hS hne
    -- What a trace of an edge answers, from the nodes in progress `n :: S`
    have edge : ∀ (f' : Nat) (cs : List Nat), f = f' + 1 → free (n :: S) g.length ≤ f' →
        Verdict.all (cs.map (trace g f' (n :: S))) ≠ no →
        ∀ c ∈ cs, ∀ j, j < k → ∀ w, log[j]? = some (owner c, w) → ok c w := by
      intro f' cs hf' hf2 hall c hc j hj w hw
      have hallno : no ∉ cs.map (trace g f' (n :: S)) := fun h => hall ((all_eq_no_iff _).2 h)
      have hcne : trace g f' (n :: S) c ≠ no := fun h => hallno (List.mem_map.2 ⟨c, hc, h⟩)
      by_cases hcn : c = n
      · subst hcn
        exact ih j hj c S f w hw hn hf
          (fun z hz j' hj' w' hw' => hS z hz j' (by omega) w' hw') (hf' ▸ hne)
      · by_cases hcS : c ∈ S
        · exact hS c hcS j hj w hw
        · refine ih j hj c (n :: S) f' w hw (by simp [hcn, hcS]) hf2 ?_ hcne
          intro z hz j' hj' w' hw'
          rcases List.mem_cons.1 hz with rfl | hz
          · exact ih j' (by omega) z S f w' hw' hn hf
              (fun z' hz' j'' hj'' w'' hw'' => hS z' hz' j'' (by omega) w'' hw'') (hf' ▸ hne)
          · exact hS z hz j' (by omega) w' hw'
    cases hnode : g.node n with
    | leaf w =>
      rw [trace_leaf_of_not_mem f hn hnode] at hne
      cases w with
      | yes => exact hP.leaf_yes k n v hk hnode
      | neutral => exact hP.leaf_neutral k n v hk hnode
      | no => exact absurd rfl hne
    | phi cs =>
      obtain ⟨f', rfl, hf2⟩ := free_pos hn hnode (by simp) hf
      have htr : trace g (f' + 1) S n = Verdict.all (cs.map (trace g f' (n :: S))) := by
        simp [trace, hn, hnode]
      rw [htr] at hne
      obtain ⟨c, hc, j, hj, w, hw, himp⟩ := hP.phi_edge k n v cs hk hnode
      exact himp (edge f' cs rfl hf2 hne c hc j hj w hw)
    | alt cs =>
      obtain ⟨f', rfl, hf2⟩ := free_pos hn hnode (by simp) hf
      have htr : trace g (f' + 1) S n = Verdict.some (cs.map (trace g f' (n :: S))) := by
        simp [trace, hn, hnode]
      rw [htr] at hne
      obtain ⟨hcs, hall⟩ := hP.alt_ways k n v cs hk hnode
      -- One way to find it that the trace does not answer `no` for
      have hex : ∃ c ∈ cs, trace g f' (n :: S) c ≠ no := by
        by_cases hy : yes ∈ cs.map (trace g f' (n :: S))
        · obtain ⟨c, hc, h⟩ := List.mem_map.1 hy
          exact ⟨c, hc, by rw [h]; simp⟩
        · have hno : no ∉ cs.map (trace g f' (n :: S)) := by
            intro h
            apply hne
            rw [some_eq]
            simp [hy, h]
          obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil cs hcs
          exact ⟨c, hc, fun h => hno (List.mem_map.2 ⟨c, hc, h⟩)⟩
      obtain ⟨c, hc, hcne⟩ := hex
      obtain ⟨j, hj, w, hw, himp⟩ := hall c hc
      apply himp
      by_cases hcn : c = n
      · subst hcn
        exact ih j hj c S (f' + 1) w hw hn hf
          (fun z hz j' hj' w' hw' => hS z hz j' (by omega) w' hw') (by rw [htr]; exact hne)
      · by_cases hcS : c ∈ S
        · exact hS c hcS j hj w hw
        · refine ih j hj c (n :: S) f' w hw (by simp [hcn, hcS]) hf2 ?_ hcne
          intro z hz j' hj' w' hw'
          rcases List.mem_cons.1 hz with rfl | hz
          · exact ih j' (by omega) z S (f' + 1) w' hw' hn hf
              (fun z' hz' j'' hj'' w'' hw'' => hS z' hz' j'' (by omega) w'' hw'') (by rw [htr]; exact hne)
          · exact hS z hz j' (by omega) w' hw'

/-- With nothing in progress, the trace is `yes` or `neutral` at a node
exactly when the value that each run gives it is fine. This is the
direction the analyzer needs: it is silent only on `yes`. -/
theorem Prov.sound_top {α : Type} {g : Graph} {owner : Nat → Nat} {ok : Nat → α → Prop}
    {log : Log α} (hP : Prov g owner ok log) {k n : Nat} {v : α}
    (hk : log[k]? = some (owner n, v)) (hy : trace g g.length [] n = yes) : ok n v :=
  hP.sound k n [] g.length v hk (by simp) (by simp [free_nil])
    (fun z hz => by simp at hz) (by rw [hy]; simp)

end ZerologLintCtx
