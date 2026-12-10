import ZerologLintCtx.Sound
import ZerologLintCtx.Value

/-!
# The program the tracer reads

A function in SSA form, as `go/ssa` gives it and `internal/chain` traces it:
blocks, Phis at the top of each block, and the calls of zerolog between them.
`Prog` is the shape. `Prog.step` is what running it does, which is the
ground the soundness theorem (`silent_sound`) is stated on: the value that
each instruction gives, when each branch can go either way.

What this models is the SSA the tracer reads, and not Go: that go/ssa builds
this SSA from the source is the stated hypothesis of roadmap #404. The
differential test (`TestProgramAgreesWithLean`, `internal/chain/lean_test.go`)
reads the SSA of generated programs into this shape, and holds the analyzer to
the verdict of `verdictAt`.
-/

namespace ZerologLintCtx

open Verdict

/-- One instruction, by what the tracer follows of it. The id of an
instruction is the id of the value it gives. -/
inductive Op where
  /-- A parameter, or the value of a call that nothing is known of: it may be
  any value of the chain. -/
  | unknown
  /-- The nil event, an operand that is not an instruction in go/ssa. -/
  | nilConst
  /-- A call of the `entry`th function or method of the catalog on `recv`, the
  id of its receiver when it is a method. `fresh` tells that the context it is
  given is `context.Background()` or `TODO()`. -/
  | call (entry : Nat) (recv : Option Nat) (fresh : Bool)
  /-- A Phi: the value of the edge that its block was entered by, in the order
  of the block's `preds`. -/
  | phi (edges : List Nat)
  /-- The parameter of a func literal that returns it: `args` are what its
  calls pass for it, one for each call, which is what the tracer reads of the
  parameter (`traceArguments`, `tracing.go:405`). It is not an instruction. -/
  | litParam (args : List Nat)
  /-- A call of the func literal whose parameter is `param`, which `arg`
  is passed for, and whose result is that argument. -/
  | litCall (param arg : Nat)
  deriving DecidableEq, Repr

/-- A basic block: the blocks that lead to it, its Phis, its other
instructions in order, and the blocks it leads to. A block with no successor
returns, one with two ends in an `if`, and either may be taken. -/
structure Block where
  preds : List Nat
  phis : List Nat
  instrs : List Nat
  succs : List Nat
  deriving DecidableEq, Repr

/-- A function. Block `0` is its entry, and has no Phi. -/
structure Prog where
  ops : List Op
  blocks : List Block
  deriving DecidableEq, Repr

/-- Every id in range, and each instruction where it belongs. The theorems of
`Adequate.lean` do not need it: it is what the program reader checks of what
it is given, so that the model is not asked about what no function is. -/
def Prog.wf (p : Prog) : Bool :=
  let n := p.ops.length
  let nb := p.blocks.length
  nb > 0 &&
  p.ops.all (fun
    | .call ei recv _ => ei < catalog.length && recv.all (· < n)
    | .phi edges => edges.all (· < n)
    | .litParam args => args.all (· < n)
    | .litCall param arg => arg < n && (match p.ops[param]? with
        | some (.litParam args) => args.contains arg
        | _ => false)
    | _ => true) &&
  p.blocks.all (fun b =>
    b.preds.all (· < nb) && b.succs.all (· < nb) &&
    b.phis.all (fun x => match p.ops[x]? with | some (.phi _) => true | _ => false) &&
    b.instrs.all (fun x => match p.ops[x]? with
      | some (.phi _) => false | some (.litParam _) => false | some _ => true | none => false)) &&
  (p.blocks[0]?.all (·.phis.isEmpty))

/-! ## Running it -/

/-- The value of `x` the last time it was defined. -/
def lookup (log : Log Val) (x : Nat) : Option Val :=
  (log.reverse.find? fun e => e.1 == x).map (·.2)

theorem lookup_spec {log : Log Val} {x : Nat} {v : Val} (h : lookup log x = some v) :
    ∃ j : Nat, log[j]? = some (x, v) := by
  unfold lookup at h
  obtain ⟨e, he, hv⟩ := Option.map_eq_some_iff.1 h
  have hx : e.1 = x := by
    have := List.find?_some he
    simpa using this
  have hmem : e ∈ log.reverse := List.mem_of_find?_eq_some he
  obtain ⟨j, hj, hje⟩ := List.getElem_of_mem (List.mem_reverse.1 hmem)
  refine ⟨j, ?_⟩
  rw [List.getElem?_eq_getElem hj, hje]
  obtain ⟨a, b⟩ := e
  simp at hx hv
  simp [hx, hv]

/-- The value a Phi of the block `b`, entered from `prev`, takes: the edge that
`prev` is, read from `log`, the values before the block. -/
def Prog.phiVal (p : Prog) (b : Block) (prev : Nat) (log : Log Val) (x : Nat) : Option Val :=
  match p.ops[x]? with
  | some (.phi edges) =>
    match edges[b.preds.idxOf prev]? with
    | some c => lookup log c
    | none => none
  | _ => none

/-- The Phis of `b` at the top of it, which all read the values from before the
block: a Phi that reads another of the same block takes its value from the
iteration before. -/
def Prog.phiEntries (p : Prog) (b : Block) (prev : Nat) (log : Log Val) : Log Val :=
  b.phis.filterMap fun x => (p.phiVal b prev log x).map (x, ·)

/-- Where a run is: the block and the place in it, the block it came from, and
what each instruction gave, in order. -/
structure St where
  blk : Nat
  idx : Nat
  prev : Nat
  log : Log Val
  deriving DecidableEq, Repr

/-- The value of the receiver of a call, read from `log`, which a function has none of. -/
def recvVal (log : Log Val) : Option Nat → Option Val
  | none => some Val.nil
  | some r => lookup log r

/-- The logs that the instruction `x` can leave, from `log`. A call has the
value that zerolog's source says it gives (`Entry.results`), for the value
the receiver has. One that gives a value of the chain, and that nothing is
known of, gives any. A call that gives none leaves the log. A call with a
receiver nothing was defined for does not run. -/
def Prog.exec (p : Prog) (x : Nat) (log : Log Val) : List (Log Val) :=
  match p.ops[x]? with
  | none => []
  | some .unknown => Val.all.map fun v => log ++ [(x, v)]
  | some .nilConst => [log ++ [(x, .nil)]]
  | some (.phi _) => []
  | some (.litParam _) => []
  | some (.litCall param arg) =>
    match lookup log arg with
    | some v => [log ++ [(param, v), (x, v)]]
    | none => []
  | some (.call ei recv fresh) =>
    match catalog[ei]? with
    | none => []
    | some e =>
      match recvVal log recv with
      | none => []
      | some r =>
        match e.results fresh r with
        | some w => [log ++ [(x, w)]]
        | none => if e.result = .none then [log] else Val.all.map fun v => log ++ [(x, v)]

/-- One step of a run: the next instruction of the block, or, at the end of
it, any block it leads to, with that block's Phis. -/
def Prog.step (p : Prog) (s : St) : List St :=
  match p.blocks[s.blk]? with
  | none => []
  | some b =>
    match b.instrs[s.idx]? with
    | some x => (p.exec x s.log).map fun log => { s with idx := s.idx + 1, log }
    | none =>
      b.succs.filterMap fun t =>
        match p.blocks[t]? with
        | some bt => some ⟨t, 0, s.blk, s.log ++ p.phiEntries bt s.blk s.log⟩
        | none => none

/-- Every state a run of `p` can be in. -/
inductive Reach (p : Prog) : St → Prop where
  | init : Reach p ⟨0, 0, 0, []⟩
  | step {s t : St} : Reach p s → t ∈ p.step s → Reach p t

end ZerologLintCtx
