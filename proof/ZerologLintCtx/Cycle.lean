import ZerologLintCtx.Verdict

/-!
# A trace in progress is neutral

`internal/chain/memo.go` `traceMemo.trace` answers `neutral` for a value that
is reached again while its own trace is in progress, so an edge of a Phi in a
loop, a store that reaches itself, or a recursive call of a func literal adds
no source of its own (`docs/ARCHITECTURE.md` "Cycles"). This file states
exactly when that is right.

The model is the graph the trace walks. Its nodes are the keys of the memo,
a value in a trace state, so a value reached in another state is another
node. A node is a source with a verdict, a value that merges what it is made
of with `all` (a Phi, the stores that reach a load, the calls of a func
literal; a chain method on one value is a Phi of one edge), or a value that
merges ways to find it with `some` (`Verdict.or`, which `tracing.go` uses at
five call sites).

* `trace_eq_no_iff` and `trace_eq_yes_iff`: if every node is a source or an
  `all` merge, the trace of a node answers from the sources it can reach by
  any path, loops walked any number of times, and not from the order of the
  walk. That is the verdict of the loop unrolled for good, and the verdict of
  a node reached through a cycle is neutral exactly because the trace in
  progress already holds that node's sources.
* `trace_phi_eq`: the answer of such a node is the merge of the answers of
  its edges, each traced alone. The traces from two nodes of one cycle do not
  disagree.
* `alt_cycle_entry_matters`: the hypothesis is needed. With a `some` on the
  cycle, the answer depends on where the walk enters it.

`traceMemo` itself, which keeps a verdict found with a value taken as neutral
for as long as that value's frame is on the stack, is not modelled here. This
is the trace without the memo, which the memo must agree with.
`TestTraceMemoAgreesWithLean` (`internal/chain/lean_memo_test.go`) holds it
to that on generated graphs, loops included, traced in two orders through one
memo.
`keepForever_wrong` shows that the memo needs the rule about frames.
-/

namespace ZerologLintCtx

open Verdict

/-- A node of the graph the trace walks. The edges are ids of nodes. -/
inductive Node where
  /-- A value that is a source, or that nothing is known of: `yes` for a
  `Ctx` call, `no` for an unknown source, `neutral` for a nil event. -/
  | leaf (v : Verdict)
  /-- A value made of several others, every one of which must have context:
  merged with `all`. -/
  | phi (cs : List Nat)
  /-- A value found in one of several ways, any of which will do: merged
  with `some`. -/
  | alt (cs : List Nat)
  deriving DecidableEq, Repr

namespace Node

/-- The values a node is made of. -/
def children : Node → List Nat
  | leaf _ => []
  | phi cs => cs
  | alt cs => cs

end Node

/-- The graph: node `i` is `g[i]`. An id outside it is a value nothing is
known of, which is `no`. -/
abbrev Graph := List Node

def Graph.node (g : Graph) (i : Nat) : Node := (g[i]?).getD (Node.leaf no)

/-- Every node is a source or an `all` merge: nothing on a cycle merges with
`some`. This is the hypothesis. -/
def Graph.PhiOnly (g : Graph) : Prop := ∀ i cs, g.node i ≠ Node.alt cs

/-- `traceMemo.trace` without its memo, `memo.go:61-99`, and `all` and `some`
of the value's edges. `stack` holds the nodes in progress, which answer
`neutral`. `fuel` only makes the function total: it is enough when it is at
least the number of nodes (`trace_eq_no_iff`), as a trace never enters a node
twice while it is in progress. At `0` a node that is made of others answers
`neutral`. -/
def trace (g : Graph) : Nat → List Nat → Nat → Verdict
  | 0, stack, x =>
    if x ∈ stack then neutral else
    match g.node x with
    | .leaf v => v
    | _ => neutral
  | f + 1, stack, x =>
    if x ∈ stack then neutral else
    match g.node x with
    | .leaf v => v
    | .phi cs => Verdict.all (cs.map (trace g f (x :: stack)))
    | .alt cs => Verdict.some (cs.map (trace g f (x :: stack)))

/-- A path from `x` to `y` through nodes that are not in `S`. With `S = []`,
it is any walk along the edges, which may go round a cycle. -/
inductive Path (g : Graph) (S : List Nat) : Nat → Nat → Prop where
  | refl {x} : x ∉ S → Path g S x x
  | step {x c y} : x ∉ S → c ∈ (g.node x).children → Path g S c y → Path g S x y

/-- `x` is made of `y`, through any number of edges. -/
def Reaches (g : Graph) (x y : Nat) : Prop := Path g [] x y

/-- The number of ids below `n` that are not in `S`. -/
def free (S : List Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => free S n + if n ∈ S then 0 else 1

theorem free_nil (n : Nat) : free [] n = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [free, ih]

theorem free_cons_le (x : Nat) (S : List Nat) (n : Nat) : free (x :: S) n ≤ free S n := by
  induction n with
  | zero => simp [free]
  | succ n ih =>
    simp only [free]
    have : (if n ∈ x :: S then 0 else 1) ≤ (if n ∈ S then 0 else 1) := by
      by_cases h : n ∈ S <;> by_cases h' : n = x <;> simp [h, h']
    omega

theorem free_cons_lt {x : Nat} {S : List Nat} {n : Nat} (hx : x < n) (hS : x ∉ S) :
    free (x :: S) n < free S n := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [free]
    by_cases h : x = n
    · subst h
      have := free_cons_le x S x
      simp [hS]
      omega
    · have := ih (by omega)
      have : (if n ∈ x :: S then 0 else 1) ≤ (if n ∈ S then 0 else 1) := by
        by_cases h1 : n ∈ S <;> simp [h1, Ne.symm h]
      omega

theorem node_lt {g : Graph} {x : Nat} {v : Node} (h : g.node x = v) (hv : ∀ w, v ≠ Node.leaf w) :
    x < g.length := by
  unfold Graph.node at h
  by_cases hx : x < g.length
  · exact hx
  · rw [List.getElem?_eq_none (by omega)] at h
    exact absurd h.symm (by simpa using hv no)

theorem Path.weaken {g : Graph} {S T : List Nat} (hST : ∀ z, z ∈ S → z ∈ T) {x y : Nat}
    (p : Path g T x y) : Path g S x y := by
  induction p with
  | refl h => exact Path.refl fun hm => h (hST _ hm)
  | step h hc _ ih => exact Path.step (fun hm => h (hST _ hm)) hc ih

/-- A walk that avoids `S` and then `x` either avoids `x` too, or reaches `x`,
and then goes on from an edge of `x` that avoids `x`: the last time it is at
`x`. -/
theorem Path.avoid {g : Graph} {S : List Nat} {x : Nat} (hx : x ∉ S) {a y : Nat}
    (p : Path g S a y) :
    Path g (x :: S) a y ∨ (∃ c ∈ (g.node x).children, Path g (x :: S) c y) ∨ y = x := by
  induction p with
  | @refl a h =>
    by_cases hax : a = x
    · exact Or.inr (Or.inr hax)
    · exact Or.inl (Path.refl (by simp [h, hax]))
  | @step a c y' h hc _ ih =>
    by_cases hax : a = x
    · subst hax
      rcases ih with ih | ⟨c', hc', ih⟩ | ih
      · exact Or.inr (Or.inl ⟨c, hc, ih⟩)
      · exact Or.inr (Or.inl ⟨c', hc', ih⟩)
      · exact Or.inr (Or.inr ih)
    · rcases ih with ih | ih | ih
      · exact Or.inl (Path.step (by simp [h, hax]) hc ih)
      · exact Or.inr (Or.inl ih)
      · exact Or.inr (Or.inr ih)

/-- Where a walk from `x` that is not at `x` at its end goes: from an edge of
`x`, avoiding `x`. -/
theorem Path.first_edge {g : Graph} {S : List Nat} {x y : Nat} (hx : x ∉ S) (hy : y ≠ x)
    (p : Path g S x y) : ∃ c ∈ (g.node x).children, Path g (x :: S) c y := by
  rcases Path.avoid hx p with h | h | h
  · cases h with
    | refl h => simp at h
    | step h => simp at h
  · exact h
  · exact absurd h hy

/-- The nodes `y` that satisfy `P` that `x` can reach by a path through nodes
outside `S`, for an `x` that is made of others. -/
theorem exists_path_phi {g : Graph} {S : List Nat} {x : Nat} {cs : List Nat}
    (hx : x ∉ S) (hn : g.node x = Node.phi cs) (P : Nat → Prop)
    (hP : ∀ y, P y → y ≠ x) :
    (∃ y, Path g S x y ∧ P y) ↔ ∃ c ∈ cs, ∃ y, Path g (x :: S) c y ∧ P y := by
  constructor
  · rintro ⟨y, p, hy⟩
    obtain ⟨c, hc, p'⟩ := Path.first_edge hx (hP y hy) p
    rw [hn] at hc
    exact ⟨c, hc, y, p', hy⟩
  · rintro ⟨c, hc, y, p, hy⟩
    refine ⟨y, Path.step hx ?_ (p.weaken fun z hz => List.mem_cons_of_mem x hz), hy⟩
    rw [hn]
    exact hc

/-- A source of verdict `v` is reached from `x` by a path through nodes
outside `S`. -/
def HasLeaf (g : Graph) (S : List Nat) (x : Nat) (v : Verdict) : Prop :=
  ∃ y, Path g S x y ∧ g.node y = Node.leaf v

theorem not_path_of_mem {g : Graph} {S : List Nat} {x y : Nat} (h : x ∈ S)
    (p : Path g S x y) : False := by
  cases p with
  | refl h' => exact h' h
  | step h' => exact h' h

theorem hasLeaf_leaf {g : Graph} {S : List Nat} {x : Nat} {v w : Verdict} (hS : x ∉ S)
    (hn : g.node x = Node.leaf v) : HasLeaf g S x w ↔ v = w := by
  constructor
  · rintro ⟨y, p, hy⟩
    cases p with
    | refl _ =>
      rw [hn] at hy
      exact Node.leaf.inj hy
    | step _ hc =>
      rw [hn] at hc
      simp [Node.children] at hc
  · rintro rfl
    exact ⟨x, Path.refl hS, hn⟩

/-- What a trace answers, for a graph of sources and `all` merges. `S` holds
the nodes in progress: the trace is `no` when a source of `no` can be reached
without passing through one, and `yes` when there is none of those and a
source of `yes` can. -/
theorem trace_spec {g : Graph} (hg : g.PhiOnly) :
    ∀ (fuel : Nat) (S : List Nat) (x : Nat), free S g.length ≤ fuel →
      (trace g fuel S x = no ↔ HasLeaf g S x no) ∧
      (trace g fuel S x = yes ↔ ¬ HasLeaf g S x no ∧ HasLeaf g S x yes) := by
  intro fuel
  induction fuel with
  | zero =>
    intro S x hf
    by_cases hS : x ∈ S
    · have h1 : ¬ HasLeaf g S x no := fun ⟨y, p, _⟩ => not_path_of_mem hS p
      have h2 : ¬ HasLeaf g S x yes := fun ⟨y, p, _⟩ => not_path_of_mem hS p
      simp [trace, hS, h1, h2]
    · cases hn : g.node x with
      | leaf v =>
        have h1 := hasLeaf_leaf (w := no) hS hn
        have h2 := hasLeaf_leaf (w := yes) hS hn
        simp only [trace, hS, hn, ite_false, h1, h2]
        cases v <;> simp
      | alt cs => exact absurd hn (hg x cs)
      | phi cs =>
        exfalso
        have hlt := node_lt hn (by simp)
        have := free_cons_lt hlt hS
        omega
  | succ f ih =>
    intro S x hf
    by_cases hS : x ∈ S
    · have h1 : ¬ HasLeaf g S x no := fun ⟨y, p, _⟩ => not_path_of_mem hS p
      have h2 : ¬ HasLeaf g S x yes := fun ⟨y, p, _⟩ => not_path_of_mem hS p
      simp [trace, hS, h1, h2]
    · cases hn : g.node x with
      | leaf v =>
        have h1 := hasLeaf_leaf (w := no) hS hn
        have h2 := hasLeaf_leaf (w := yes) hS hn
        simp only [trace, hS, hn, ite_false, h1, h2]
        cases v <;> simp
      | alt cs => exact absurd hn (hg x cs)
      | phi cs =>
        have hlt := node_lt hn (by simp)
        have hfree := free_cons_lt hlt hS
        have ihc : ∀ c, (trace g f (x :: S) c = no ↔ HasLeaf g (x :: S) c no) ∧
            (trace g f (x :: S) c = yes ↔
              ¬ HasLeaf g (x :: S) c no ∧ HasLeaf g (x :: S) c yes) :=
          fun c => ih (x :: S) c (by omega)
        have hno : HasLeaf g S x no ↔ ∃ c ∈ cs, HasLeaf g (x :: S) c no :=
          exists_path_phi hS hn (fun y => g.node y = Node.leaf no)
            (fun y hy hyx => by subst hyx; rw [hn] at hy; cases hy)
        have hyes : HasLeaf g S x yes ↔ ∃ c ∈ cs, HasLeaf g (x :: S) c yes :=
          exists_path_phi hS hn (fun y => g.node y = Node.leaf yes)
            (fun y hy hyx => by subst hyx; rw [hn] at hy; cases hy)
        have htr : trace g (f + 1) S x = Verdict.all (cs.map (trace g f (x :: S))) := by
          simp [trace, hS, hn]
        have P1 : no ∈ cs.map (trace g f (x :: S)) ↔ ∃ c ∈ cs, HasLeaf g (x :: S) c no := by
          simp only [List.mem_map]
          constructor
          · rintro ⟨c, hc, h⟩
            exact ⟨c, hc, (ihc c).1.mp h⟩
          · rintro ⟨c, hc, h⟩
            exact ⟨c, hc, (ihc c).1.mpr h⟩
        have P2 : yes ∈ cs.map (trace g f (x :: S)) ↔
            ∃ c ∈ cs, ¬ HasLeaf g (x :: S) c no ∧ HasLeaf g (x :: S) c yes := by
          simp only [List.mem_map]
          constructor
          · rintro ⟨c, hc, h⟩
            exact ⟨c, hc, (ihc c).2.mp h⟩
          · rintro ⟨c, hc, h⟩
            exact ⟨c, hc, (ihc c).2.mpr h⟩
        have hyes' : Verdict.all (cs.map (trace g f (x :: S))) = yes ↔
            no ∉ cs.map (trace g f (x :: S)) ∧ yes ∈ cs.map (trace g f (x :: S)) := by
          rw [all_eq]
          by_cases h1 : no ∈ cs.map (trace g f (x :: S)) <;>
            by_cases h2 : yes ∈ cs.map (trace g f (x :: S)) <;> simp [h1, h2]
        rw [htr, all_eq_no_iff, hyes', P1, P2, hno, hyes]
        refine ⟨Iff.rfl, ?_⟩
        constructor
        · rintro ⟨hn1, c, hc, _, h⟩
          exact ⟨hn1, c, hc, h⟩
        · rintro ⟨hn1, c, hc, h⟩
          exact ⟨hn1, c, hc, fun h' => hn1 ⟨c, hc, h'⟩, h⟩

/-- With nothing in progress, a trace answers from every source the node
can reach. This is `trace` at its entry, from any node: `fuel` is the number
of nodes, which is enough. -/
theorem trace_eq_no_iff {g : Graph} (hg : g.PhiOnly) (x : Nat) :
    trace g g.length [] x = no ↔ ∃ y, Reaches g x y ∧ g.node y = Node.leaf no :=
  (trace_spec hg g.length [] x (by simp [free_nil])).1

theorem trace_eq_yes_iff {g : Graph} (hg : g.PhiOnly) (x : Nat) :
    trace g g.length [] x = yes ↔
      (∀ y, Reaches g x y → g.node y ≠ Node.leaf no) ∧
        ∃ y, Reaches g x y ∧ g.node y = Node.leaf yes := by
  have := (trace_spec hg g.length [] x (by simp [free_nil])).2
  rw [this]
  simp only [HasLeaf, Reaches, not_exists, not_and]

theorem trace_eq_neutral_iff {g : Graph} (hg : g.PhiOnly) (x : Nat) :
    trace g g.length [] x = neutral ↔
      ∀ y, Reaches g x y → g.node y ≠ Node.leaf no ∧ g.node y ≠ Node.leaf yes := by
  have e : trace g g.length [] x = neutral ↔
      ¬ trace g g.length [] x = no ∧ ¬ trace g g.length [] x = yes := by
    cases trace g g.length [] x <;> simp
  rw [e, trace_eq_no_iff hg, trace_eq_yes_iff hg]
  constructor
  · rintro ⟨hn, hy⟩ y hy'
    exact ⟨fun h => hn ⟨y, hy', h⟩,
      fun h => hy ⟨fun y' hy'' h' => hn ⟨y', hy'', h'⟩, y, hy', h⟩⟩
  · intro h
    exact ⟨fun ⟨y, hy, hn⟩ => (h y hy).1 hn, fun ⟨_, y, hy, hyes⟩ => (h y hy).2 hyes⟩

/-- A node reached through a cycle adds no source of its own: the walk's
answer for a node that is made of others is the merge of the answers for its
edges, each walked alone. So the walks from two nodes of one cycle do not
disagree, and a verdict worked out for a node inside a walk is the verdict of
the node. -/
theorem trace_phi_eq {g : Graph} (hg : g.PhiOnly) {x : Nat} {cs : List Nat}
    (hn : g.node x = Node.phi cs) :
    trace g g.length [] x = Verdict.all (cs.map (trace g g.length [])) := by
  have hleaf : ∀ v, HasLeaf g [] x v ↔ ∃ c ∈ cs, HasLeaf g [] c v := fun v => by
    constructor
    · rintro ⟨y, p, hy⟩
      cases p with
      | refl _ => rw [hn] at hy; cases hy
      | step _ hc p' =>
        rw [hn] at hc
        exact ⟨_, hc, y, p', hy⟩
    · rintro ⟨c, hc, y, p, hy⟩
      refine ⟨y, Path.step (by simp) ?_ p, hy⟩
      rw [hn]
      exact hc
  have T := fun c => trace_spec hg g.length [] c (by simp [free_nil])
  have hno : trace g g.length [] x = no ↔ no ∈ cs.map (trace g g.length []) := by
    rw [(T x).1, hleaf no]
    simp only [List.mem_map]
    constructor
    · rintro ⟨c, hc, h⟩
      exact ⟨c, hc, (T c).1.mpr h⟩
    · rintro ⟨c, hc, h⟩
      exact ⟨c, hc, (T c).1.mp h⟩
  have hyes : trace g g.length [] x = yes ↔
      no ∉ cs.map (trace g g.length []) ∧ yes ∈ cs.map (trace g g.length []) := by
    rw [(T x).2, hleaf no, hleaf yes]
    simp only [List.mem_map, not_exists, not_and]
    constructor
    · rintro ⟨hn1, c, hc, h⟩
      exact ⟨fun c hc h' => hn1 c hc ((T c).1.mp h'), c, hc, (T c).2.mpr ⟨fun h' => hn1 c hc h', h⟩⟩
    · rintro ⟨hn1, c, hc, h⟩
      exact ⟨fun c hc h' => hn1 c hc ((T c).1.mpr h'), c, hc, ((T c).2.mp h).2⟩
  have hall_no := all_eq_no_iff (cs.map (trace g g.length []))
  have hall_yes : Verdict.all (cs.map (trace g g.length [])) = yes ↔
      no ∉ cs.map (trace g g.length []) ∧ yes ∈ cs.map (trace g g.length []) := by
    rw [all_eq]
    by_cases h1 : no ∈ cs.map (trace g g.length []) <;>
      by_cases h2 : yes ∈ cs.map (trace g g.length []) <;> simp [h1, h2]
  exact Verdict.ext_of_iff (hno.trans hall_no.symm) (hyes.trans hall_yes.symm)

/-! ## A world that meets the hypothesis

The loop

```go
e := logger.Info().Ctx(ctx) // node 1: a source of yes
for cond {
    e = e.Str("k", "v")     // node 2: a chain method on the Phi, one edge
}                           // node 0: the Phi of e and the update
e.Msg("x")
```

Every node is a source or an `all` merge, so `trace_eq_yes_iff` says what the
trace answers, and the answer is `yes`. -/

def loopWorld : Graph := [Node.phi [1, 2], Node.leaf yes, Node.phi [0]]

theorem loopWorld_phiOnly : loopWorld.PhiOnly := by
  intro i cs h
  unfold Graph.node loopWorld at h
  rcases i with _ | _ | _ | i <;> simp at h

/-- A set of nodes closed under the edges holds every node a walk from one
of them reaches. -/
theorem Path.closed {g : Graph} {S : List Nat} {x y : Nat} (I : Nat → Prop)
    (hI : ∀ z, I z → ∀ c ∈ (g.node z).children, I c) (hx : I x) (p : Path g S x y) : I y := by
  induction p with
  | refl _ => exact hx
  | step _ hc _ ih => exact ih (hI _ hx _ hc)

/-- The witness, through the theorem: the trace of the loop is `yes`, since
the one source it reaches is. -/
theorem loopWorld_yes : trace loopWorld loopWorld.length [] 0 = yes := by
  rw [trace_eq_yes_iff loopWorld_phiOnly]
  constructor
  · intro y hy
    have h : y < 3 := Path.closed (I := fun z => z < 3)
      (fun z hz c hc => by
        match z, hz with
        | 0, _ => simp [Graph.node, loopWorld, Node.children] at hc; omega
        | 1, _ => simp [Graph.node, loopWorld, Node.children] at hc
        | 2, _ => simp [Graph.node, loopWorld, Node.children] at hc; omega)
      (by decide) hy
    match y, h with
    | 0, _ => simp [Graph.node, loopWorld]
    | 1, _ => simp [Graph.node, loopWorld]
    | 2, _ => simp [Graph.node, loopWorld]
  · refine ⟨1, ?_, by simp [Graph.node, loopWorld]⟩
    exact Path.step (x := 0) (c := 1) (y := 1) (by simp)
      (by simp [Graph.node, loopWorld, Node.children]) (Path.refl (by simp))

/-! ## The guards are needed -/

/-- `trace`, with `r` as the answer for a node in progress in place of
`neutral`. -/
def traceAs (r : Verdict) (g : Graph) : Nat → List Nat → Nat → Verdict
  | 0, stack, x =>
    if x ∈ stack then r else
    match g.node x with
    | .leaf v => v
    | _ => neutral
  | f + 1, stack, x =>
    if x ∈ stack then r else
    match g.node x with
    | .leaf v => v
    | .phi cs => Verdict.all (cs.map (traceAs r g f (x :: stack)))
    | .alt cs => Verdict.some (cs.map (traceAs r g f (x :: stack)))

theorem traceAs_neutral (g : Graph) :
    ∀ (f : Nat) (S : List Nat) (x : Nat), traceAs neutral g f S x = trace g f S x := by
  intro f
  induction f with
  | zero => intro S x; simp [traceAs, trace]
  | succ f ih =>
    intro S x
    have h : ∀ S' : List Nat, traceAs neutral g f S' = trace g f S' := fun S' => funext (ih S')
    simp [traceAs, trace, h]

/-- Taking a node in progress for `no` reports every loop: here the one
source the loop reaches has context. -/
theorem inProgress_no_wrong :
    traceAs no loopWorld 3 [] 0 = no ∧ trace loopWorld 3 [] 0 = yes := by
  decide

/-- Taking a node in progress for `yes` accepts a cycle that no source feeds:
a Phi of itself. With `neutral`, it has no source, and is reported. -/
theorem inProgress_yes_wrong :
    traceAs yes [Node.phi [0]] 1 [] 0 = yes ∧ trace [Node.phi [0]] 1 [] 0 = neutral := by
  decide

/-! ## A verdict is kept only while its frame is

`traceMemo.trace` (`memo.go:61-99`) keeps the verdict of each value it traces,
so that a chain of Phis is not traced once per path. A verdict found with a
value in progress taken as `neutral` holds only while that value's frame is
on the stack (`memo.go:14-22`). `traceKeep` keeps every verdict for good,
which is the bug that `traceMemo.holds` guards against. -/

/-- `trace`, with a memo `m` that keeps the verdict of every node it finishes,
and answers from it for good. It returns the verdict and the memo. -/
def traceKeep (g : Graph) :
    Nat → List Nat → List (Nat × Verdict) → Nat → Verdict × List (Nat × Verdict)
  | 0, stack, m, x =>
    if x ∈ stack then (neutral, m) else
    match g.node x with
    | .leaf v => (v, m)
    | _ => (neutral, m)
  | f + 1, stack, m, x =>
    if x ∈ stack then (neutral, m) else
    match m.lookup x with
    | some v => (v, m)
    | none =>
      match g.node x with
      | .leaf v => (v, m)
      | .phi cs =>
        let r := cs.foldl (fun (acc : List Verdict × List (Nat × Verdict)) c =>
          let r := traceKeep g f (x :: stack) acc.2 c
          (acc.1 ++ [r.1], r.2)) ([], m)
        (Verdict.all r.1, (x, Verdict.all r.1) :: r.2)
      | .alt cs =>
        let r := cs.foldl (fun (acc : List Verdict × List (Nat × Verdict)) c =>
          let r := traceKeep g f (x :: stack) acc.2 c
          (acc.1 ++ [r.1], r.2)) ([], m)
        (Verdict.some r.1, (x, Verdict.some r.1) :: r.2)

/-- Two Phis that lead to each other, one to a source of `yes`, the other to
a source of `no`:

```
a = phi(b, yes)    // node 0
b = phi(a, no)     // node 1
```
-/
def memoWorld : Graph := [Node.phi [1, 2], Node.phi [0, 3], Node.leaf yes, Node.leaf no]

/-- `a` is made of `b`, which is made of a source of `no`, so `a` is `no`. A
trace of `b` first finds `a` as `yes`, since `b` is in progress and neutral
there, and a memo that keeps that answers `yes` for `a` once the trace of `b`
is done. -/
theorem keepForever_wrong :
    memoWorld.PhiOnly ∧ Reaches memoWorld 0 3 ∧ memoWorld.node 3 = Node.leaf no ∧
      trace memoWorld 4 [] 0 = no ∧
      (traceKeep memoWorld 4 [] (traceKeep memoWorld 4 [] [] 1).2 0).1 = yes := by
  refine ⟨?_, ?_, by decide, by decide, by decide⟩
  · intro i cs h
    unfold Graph.node memoWorld at h
    rcases i with _ | _ | _ | _ | i <;> simp at h
  · exact Path.step (x := 0) (c := 1) (y := 3) (by simp) (by decide)
      (Path.step (x := 1) (c := 3) (y := 3) (by simp) (by decide) (Path.refl (by simp)))

/-! ## The hypothesis is needed

A `some` on a cycle. The Phi 0 is made of a source of `yes` and of the `some`
2, which is found as a source of `no` or as the Phi 0. -/

def altCycle : Graph := [Node.phi [1, 2], Node.leaf yes, Node.alt [3, 0], Node.leaf no]

/-- The walk's answer depends on where it enters the cycle: from 0 it is
`no`, from 2 it is `yes`, though 0 and 2 are made of each other. Neither
answer is the merge of the answers of the edges: the one for 0 would be
`all [yes, yes]`. -/
theorem alt_cycle_entry_matters :
    ¬ altCycle.PhiOnly ∧ Reaches altCycle 0 2 ∧ Reaches altCycle 2 0 ∧
      trace altCycle 4 [] 0 = no ∧ trace altCycle 4 [] 2 = yes ∧
      trace altCycle 4 [] 0 ≠ Verdict.all ([1, 2].map (trace altCycle 4 [])) := by
  refine ⟨?_, ?_, ?_, by decide, by decide, by decide⟩
  · intro h
    exact h 2 [3, 0] (by decide)
  · exact Path.step (x := 0) (c := 2) (y := 2) (by simp) (by decide) (Path.refl (by simp))
  · exact Path.step (x := 2) (c := 0) (y := 0) (by simp) (by decide) (Path.refl (by simp))

end ZerologLintCtx
