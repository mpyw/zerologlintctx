import ZerologLintCtx.Prog

/-!
# The tracer on a program, and what it is worth

`graphOf p` is the graph that `internal/chain/tracing.go` walks for the
program `p`: a node is a value in a trace state, a Phi is a node of its
edges, a call of zerolog is a source or a node of its receiver
(`traceUncached`, `tracing.go:165-194`), and the answer is `Cycle.trace` on
it. `silent_sound` says what a silent terminator is worth, for every run
of the program, whatever its loops.
-/

namespace ZerologLintCtx

open Verdict

/-! ## Naming the nodes

A node is a value in a trace state, and a nil event in `traceSource`, which
is neutral there (`tracing.go:213-218`), and that is a node of its own. -/

def ZType.idx : ZType → Nat
  | .none => 0
  | .event => 1
  | .logger => 2
  | .context => 3

def ZType.ofIdx : Nat → ZType
  | 1 => .event
  | 2 => .logger
  | 3 => .context
  | _ => .none

theorem ZType.ofIdx_idx (t : ZType) : ZType.ofIdx t.idx = t := by cases t <;> rfl

theorem ZType.idx_lt (t : ZType) : t.idx < 4 := by cases t <;> decide

theorem Sources.toNat_lt (a : Sources) : a.toNat < 8 := by
  rcases a with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide

def TraceState.idx (st : TraceState) : Nat := st.typ.idx * 8 + st.accepts.toNat

def TraceState.ofIdx (i : Nat) : TraceState := ⟨ZType.ofIdx (i / 8), Sources.ofNat (i % 8)⟩

theorem TraceState.idx_lt (st : TraceState) : st.idx < 32 := by
  have := ZType.idx_lt st.typ
  have := Sources.toNat_lt st.accepts
  unfold TraceState.idx
  omega

theorem TraceState.ofIdx_idx (st : TraceState) : TraceState.ofIdx st.idx = st := by
  have h1 := Sources.toNat_lt st.accepts
  have e1 : (st.typ.idx * 8 + st.accepts.toNat) / 8 = st.typ.idx := by omega
  have e2 : (st.typ.idx * 8 + st.accepts.toNat) % 8 = st.accepts.toNat := by omega
  unfold TraceState.ofIdx TraceState.idx
  rw [e1, e2, ZType.ofIdx_idx, Sources.toNat_ofNat]

/-- The node of the value `x` in the state `st`. `src` is the node of a nil
event as a source. -/
def nodeId (x : Nat) (st : TraceState) (src : Bool) : Nat :=
  x * 64 + st.idx * 2 + (if src then 1 else 0)

/-- The value a node is of. -/
def owner (n : Nat) : Nat := n / 64

/-- The state a node is traced in. -/
def stateOf (n : Nat) : TraceState := TraceState.ofIdx (n % 64 / 2)

theorem owner_nodeId (x : Nat) (st : TraceState) (src : Bool) : owner (nodeId x st src) = x := by
  have := st.idx_lt
  unfold owner nodeId
  cases src <;> simp <;> omega

theorem stateOf_nodeId (x : Nat) (st : TraceState) (src : Bool) :
    stateOf (nodeId x st src) = st := by
  have := st.idx_lt
  unfold stateOf nodeId
  have : (x * 64 + st.idx * 2 + (if src then 1 else 0)) % 64 / 2 = st.idx := by
    cases src <;> simp <;> omega
  rw [this, TraceState.ofIdx_idx]

/-- The node of the edge `x` of a Phi, traced in `st`: a nil event is neutral
there (`traceSource`). The receiver of a call is traced as it is
(`traceValue`), so a nil event that a method is called on is a `no`. -/
def Prog.edgeNode (p : Prog) (x : Nat) (st : TraceState) : Nat :=
  nodeId x st (p.ops[x]? == some .nilConst)

/-- `traceUncached`, `tracing.go:165-194`, for a value that is a node. -/
def nodeOf (p : Prog) (n : Nat) : Node :=
  let x := owner n
  let st := stateOf n
  let src := n % 2 == 1
  match p.ops[x]? with
  | none => .leaf no
  | some .unknown => .leaf no
  | some .nilConst => if src then .leaf neutral else .leaf no
  | some (.call ei recv fresh) =>
    match catalog[ei]? with
    | none => .leaf no
    | some e =>
      if st ∈ TraceState.states ∧ e.result = st.typ ∧ src = false then
        if st.setsCtx e.expected then .leaf (Verdict.ofBool !fresh)
        else
          match st.receiverState e.expected, recv with
          | some st', some r => .phi [nodeId r st' false]
          | _, _ => .leaf no
      else .leaf no
  | some (.phi edges) =>
    if src = false ∧ st ∈ TraceState.states then .phi (edges.map fun c => p.edgeNode c st)
    else .leaf no
  -- `traceArguments`, `tracing.go:405`: every call must pass one with context
  | some (.litParam args) =>
    if src = false ∧ st ∈ TraceState.states ∧ args ≠ [] then .phi (args.map fun a => nodeId a st false)
    else .leaf no
  -- `traceReturns`, `tracing.go:641`: the parameter that it returns, or else
  -- the argument that this call passes for it
  | some (.litCall param arg) =>
    if src = false ∧ st ∈ TraceState.states then .alt [nodeId param st false, nodeId arg st false]
    else .leaf no

/-- The graph of `p`: a node for each value in each state. -/
def Prog.graph (p : Prog) : Graph := (List.range (p.ops.length * 64)).map (nodeOf p)

theorem Prog.graph_node (p : Prog) (n : Nat) : p.graph.node n = nodeOf p n := by
  unfold Graph.node Prog.graph
  by_cases h : n < p.ops.length * 64
  · simp [h]
  · have hx : p.ops[owner n]? = none := by
      apply List.getElem?_eq_none
      unfold owner
      omega
    simp [h, nodeOf, hx]

/-- What the trace answers for the value `x`, which is the receiver of a
terminator: `receiverHasCtx` reads `traceEvent` (`tracing.go:568-571`). -/
def Prog.verdictAt (p : Prog) (x : Nat) : Verdict :=
  trace p.graph p.graph.length [] (nodeId x TraceState.event false)

end ZerologLintCtx
