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
differential test (`TestProgramAgreesWithLean`, `lean_program_test.go`)
reads the SSA of generated programs into this shape, and holds the analyzer to
the verdict of `verdictAt`.
-/

namespace ZerologLintCtx

open Verdict

/-- The index of an element of an array or slice, as the tracer tells two of
them apart (`place.go`, `sel`, `Place.covers`). -/
inductive Ix where
  /-- A constant: the same constant is the same element, and another one is
  another element. -/
  | const (k : Nat)
  /-- The variable `j`, which has one value wherever it is met, as a
  parameter does (`storeWalk.indexOnce`, `store.go:2633`). The same variable is
  the same element. -/
  | once (j : Nat)
  /-- A value that may be another on each run of the instruction that
  computes it, as the counter of a loop is: it may be any element, even the
  one an earlier run of the same index wrote. -/
  | many
  deriving DecidableEq, Repr

/-- One step from a place into what is in it: a field of a struct, or an
element of an array or slice (`place.go`, `sel`). -/
inductive Sel where
  | fld (k : Nat)
  | elem (ix : Ix)
  deriving DecidableEq, Repr

/-- An address, as `PlaceOf` reads it (`place.go:227`): the variable it is in,
and the fields and elements selected from it, outermost first. -/
structure Place where
  root : Nat
  path : List Sel
  deriving DecidableEq, Repr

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
  parameter (`traceArguments`, `tracing.go:436`). It is not an instruction. -/
  | litParam (args : List Nat)
  /-- A call of the func literal whose parameter is `param`, which `arg`
  is passed for, and whose result is that argument. -/
  | litCall (param arg : Nat)
  /-- A variable that holds chain values in its fields and elements, and its
  address. `known` is a local variable, or an array or slice that `make`
  returns: it holds the zero value, a nil event, when it is made, and the
  instruction is where it is made (`ssa.Alloc`, `ssa.MakeSlice`). A variable
  that is not `known` is what a pointer parameter points to: the caller made
  it, so what is in it is not known, and it is there from the entry of the
  function, with no instruction. -/
  | root (known : Bool)
  /-- The address of field `k` of the struct at the address `base`
  (`ssa.FieldAddr`). It is not an instruction: it names a place. -/
  | fieldAddr (base k : Nat)
  /-- The address of an element of the array or slice at the address `base`
  (`ssa.IndexAddr`). It is not an instruction either. -/
  | indexAddr (base : Nat) (ix : Ix)
  /-- A store of the value `val`, a nil event included, at the address
  `addr`. -/
  | store (addr val : Nat)
  /-- A load from the address `addr`, which gives the value that is there. A
  read of a variable by a call of a method with a pointer receiver is such a
  load, just before the call. -/
  | load (addr : Nat)
  /-- A closure made (`ssa.MakeClosure`) whose body starts at the block `entry`.
  It gives no value of the chain. The variables it captures are the roots of
  the function that makes it, which its body reads by the same ids: go/ssa
  captures a variable by its address, and `FreeVar` stands for that address. -/
  | mkClosure (entry : Nat)
  /-- A call of the closure whose body starts at the block `entry`, where it is
  made: a call whose callee is the closure itself, not a `go` or `defer`
  statement. The body runs, then the run goes on after the call. -/
  | callFn (entry : Nat)
  /-- A `defer` of the closure whose body starts at the block `entry`, where it
  is made: the body runs at the return, after the bodies deferred after it. -/
  | deferFn (entry : Nat)
  deriving DecidableEq, Repr

/-- A basic block: the blocks that lead to it, its Phis, its other
instructions in order, and the blocks it leads to. A block with no successor
returns, one with two ends in an `if`, and either may be taken. -/
structure Block where
  preds : List Nat
  phis : List Nat
  instrs : List Nat
  succs : List Nat
  /-- The block is in the body of a closure, which is a function of its own: its
  entry has no block before it, and a block of it with no successor returns to
  the call. -/
  clo : Bool := false
  /-- The block is the arm of a branch on `v != nil`, or the else arm of one on
  `v == nil`, that its one predecessor ends with: a run enters it only when
  `v` is not nil there (`Block.admits`). That go/ssa builds such a block for a
  nil check is the exporter's to read (`lean_export_test.go`). -/
  nonNil : Option Nat := none
  deriving DecidableEq, Repr

/-- A function. Block `0` is its entry, and has no Phi. -/
structure Prog where
  ops : List Op
  blocks : List Block
  /-- The closures, by the block their body starts at, that the function passes
  on where they may run at any later point: started with `go`, passed to a
  call, or stored. The tracer reads such a closure as one that escapes
  (`walkEscape`, `store.go:1839`). -/
  escapes : List Nat := []
  deriving DecidableEq, Repr

/-! ## Places

An address is a root and the selections from it (`Place`). `Prog.place`
reads one from the chain of `fieldAddr` and `indexAddr` that an address is,
as `PlaceOf` does. The tracer tells whether a store writes the place a load
reads, with `Cover`: it writes all of it on every run (`must`), or may write
it (`may`), or does not (`none`). -/

/-- How much of a place a store to another place writes (`placeCover`,
`place.go:166`). -/
inductive Cover where
  | none
  | may
  | must
  deriving DecidableEq, Repr

namespace Cover

/-- The less of the two covers: a store writes all of a place only when it
writes all of each selection. -/
def meet : Cover → Cover → Cover
  | .none, _ => .none
  | _, .none => .none
  | .may, _ => .may
  | _, .may => .may
  | .must, .must => .must

end Cover

/-- How much of the element `o` a store to the element `s` writes
(`sel.same` and `Place.covers`, `place.go:48`, `:189`). -/
def Ix.cover : Ix → Ix → Cover
  | .const a, .const b => if a = b then .must else .none
  | .once a, .once b => if a = b then .must else .may
  | _, _ => .may

/-- How much of the selection `o` a store at the selection `s` writes, given
how much a store at the element `a` writes of the element `b`. A field and an
element are not of one place. -/
def Sel.coverWith (ixc : Ix → Ix → Cover) : Sel → Sel → Cover
  | .fld a, .fld b => if a = b then .must else .none
  | .elem a, .elem b => ixc a b
  | _, _ => .none

/-- How much of the place `q` a store to the place `s` writes, `Place.covers`
(`place.go:189`): none when they are not of one root, or the store is to a
longer place. -/
def Place.coverWith (ixc : Ix → Ix → Cover) (s q : Place) : Cover :=
  if s.root ≠ q.root ∨ q.path.length < s.path.length then .none
  else (s.path.zip q.path).foldl (fun c ab => c.meet (Sel.coverWith ixc ab.1 ab.2)) .must

/-- `Sel.coverWith` of the tracer. -/
abbrev Sel.cover : Sel → Sel → Cover := Sel.coverWith Ix.cover

/-- `Place.coverWith` of the tracer. -/
abbrev Place.cover : Place → Place → Cover := Place.coverWith Ix.cover

/-- The place of the address `y`, found through at most `f` addresses: the
variable that its chain of fields and elements starts in. -/
def Prog.placeOf (p : Prog) : Nat → Nat → Option Place
  | 0, _ => none
  | f + 1, y =>
    match p.ops[y]? with
    | some (.root _) => some ⟨y, []⟩
    | some (.fieldAddr b k) => (p.placeOf f b).map fun q => { q with path := q.path ++ [.fld k] }
    | some (.indexAddr b ix) => (p.placeOf f b).map fun q => { q with path := q.path ++ [.elem ix] }
    | _ => none

/-- The place of the address `y`. A chain is as long as the program has
instructions, at most, so that is how far it is followed. -/
def Prog.place (p : Prog) (y : Nat) : Option Place := p.placeOf p.ops.length y

/-- Where an instruction is: the block, and its place in it. It is the first
one in a program that lists an instruction twice. -/
def Prog.pointOf (p : Prog) (x : Nat) : Option (Nat × Nat) :=
  (List.range p.blocks.length).findSome? fun b =>
    (p.blocks[b]?.bind fun blk => blk.instrs.findIdx? (· == x)).map fun i => (b, i)

/-- Where the closure whose body starts at the block `e` is called: each call of
it, as `closureRunsOf` finds them (`closure.go:583`), in the order of the ids. -/
def Prog.callSites (p : Prog) (e : Nat) : List (Nat × Nat) :=
  (List.range p.ops.length).filterMap fun (x : Nat) =>
    match p.ops[x]? with
    | some (.callFn e') => if e' = e then p.pointOf x else none
    | _ => none

/-- Where it is made, which is where the walk for a closure that is only called
would start if it did not look at the calls. -/
def Prog.makeSites (p : Prog) (e : Nat) : List (Nat × Nat) :=
  (List.range p.ops.length).filterMap fun (x : Nat) =>
    match p.ops[x]? with
    | some (.mkClosure e') => if e' = e then p.pointOf x else none
    | _ => none

/-- Where the closure whose body starts at the block `e` is deferred: each `defer`
of it, in the order of the ids. -/
def Prog.deferSites (p : Prog) (e : Nat) : List (Nat × Nat) :=
  (List.range p.ops.length).filterMap fun (x : Nat) =>
    match p.ops[x]? with
    | some (.deferFn e') => if e' = e then p.pointOf x else none
    | _ => none

/-- `l` with each of `xs` that it has not got added at its end. -/
def addNew (l xs : List Nat) : List Nat :=
  xs.foldl (fun acc x => if x ∈ acc then acc else acc ++ [x]) l

/-- `f` rounds of adding to `l` the steps `next` takes from what it holds,
until a round adds nothing. -/
def closeIter (next : Nat → List Nat) : Nat → List Nat → List Nat
  | 0, l => l
  | f + 1, l =>
    let l' := addNew l (l.flatMap next)
    if l'.length = l.length then l else closeIter next f l'

/-- The blocks that `b` leads to, `b` included, in as many rounds as the
program has blocks. -/
def Prog.blocksAfter (p : Prog) (b : Nat) : List Nat :=
  closeIter (fun c => ((p.blocks[c]?).map (·.succs)).getD []) (p.blocks.length + 1) [b]

/-- The blocks after `b` that return: no successor (`storeReturnsAfter`,
`store.go:2005`). A block of the function leads only to blocks of the function,
and a block of a body only to blocks of a body (`Prog.wfClo`). So for a block of
the function these are returns of the function, and for a block of a body they
are returns of a body: of that body, as no block of a body that go/ssa builds
leads into another body. -/
def Prog.returnsAfter (p : Prog) (b : Nat) : List Nat :=
  (p.blocksAfter b).filter fun c => (p.blocks[c]?).any fun blk => blk.succs.isEmpty

/-- `Prog.blocksAfter b` has `b`, and every block that a block of it leads to,
which is what the walk for a deferred closure takes it to be. -/
def Prog.afterClosed (p : Prog) (b : Nat) : Bool :=
  (p.blocksAfter b).contains b &&
    (p.blocksAfter b).all fun c => ((p.blocks[c]?).map (·.succs)).getD [] |>.all (p.blocksAfter b).contains

def Prog.cloOf (p : Prog) (b : Nat) : Bool := (p.blocks[b]?).any (·.clo)

/-- The closure whose body starts at the block `e` escapes: the function passes
it on, or it is both called and deferred, which `closureRunsOf` does not
read as runs it can see (`walkToRuns`, `store.go:1923`). Its body may run
at any point after it is made. -/
def Prog.escaping (p : Prog) (e : Nat) : Bool :=
  p.escapes.contains e || (!(p.callSites e).isEmpty && !(p.deferSites e).isEmpty)

/-- The blocks that can run after the block `b`: its successors, theirs, and
so on, in as many rounds as the program has blocks. `b` is among them only in
a loop (`Positions.following`, `value.go:120`). -/
def Prog.following (p : Prog) (b : Nat) : List Nat :=
  closeIter (fun c => ((p.blocks[c]?).map (·.succs)).getD []) (p.blocks.length + 1)
    (((p.blocks[b]?).map (·.succs)).getD [])

/-- The point `(b, i)` can run after the instruction at `m`: later in its
block, or in a block that follows it (`Positions.after`, `value.go:111`). -/
def Prog.afterPt (p : Prog) (m : Nat × Nat) (b i : Nat) : Bool :=
  (b == m.1 && decide (m.2 < i)) || (p.following m.1).contains b

/-- The variable `r` is declared in a loop: the instruction that makes it can
run after itself (`declaredInLoop`, `store.go:1948`, `Positions.Reaches`).
Each run of the loop makes another variable. -/
def Prog.inLoop (p : Prog) (r : Nat) : Bool :=
  match p.pointOf r with
  | some m => p.afterPt m m.1 m.2
  | none => false

/-- `Prog.following b` has the successors of `b`, and every block that a block
of it leads to. -/
def Prog.followClosed (p : Prog) (b : Nat) : Bool :=
  (((p.blocks[b]?).map (·.succs)).getD []).all (p.following b).contains &&
    (p.following b).all fun c => ((p.blocks[c]?).map (·.succs)).getD [] |>.all (p.following b).contains

/-- The places that the stores of `p` write, and the loads read. -/
def Prog.storePlaces (p : Prog) : List Place :=
  p.ops.filterMap fun | .store a _ => p.place a | _ => none

def Prog.loadPlaces (p : Prog) : List Place :=
  p.ops.filterMap fun | .load a => p.place a | _ => none

/-- Every id in range, and each instruction where it belongs. -/
def Prog.wfCore (p : Prog) : Bool :=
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
    | .fieldAddr b _ => b < n
    | .indexAddr b _ => b < n
    | .store a v => a < n && v < n
    | .load a => a < n
    | _ => true) &&
  p.blocks.all (fun b =>
    b.preds.all (· < nb) && b.succs.all (· < nb) &&
    b.phis.all (fun x => match p.ops[x]? with | some (.phi _) => true | _ => false) &&
    b.instrs.all (fun x => match p.ops[x]? with
      | some (.phi _) => false | some (.litParam _) => false
      | some (.fieldAddr _ _) => false | some (.indexAddr _ _) => false
      | some (.root false) => false
      | some _ => true | none => false)) &&
  (p.blocks[0]?.all (·.phis.isEmpty))

/-- What the memory of a program must be, for the walk back from a read to
find what a run left there. Every address names a place. A store never writes
all of a longer place that a load reads: a struct that is stored whole is not
modeled. The blocks lead to each other as they say, and the entry has no block
before it. -/
def Prog.wfMem (p : Prog) : Bool :=
  p.ops.all (fun
    | .store a _ => (p.place a).isSome
    | .load a => (p.place a).isSome
    | _ => true) &&
  p.storePlaces.all (fun s => p.loadPlaces.all fun q =>
    decide (q.path.length ≤ s.path.length) || s.cover q == .none) &&
  (List.range p.blocks.length).all (fun b =>
    (p.blocks[b]?).all fun blk => blk.succs.all fun t => (p.blocks[t]?).any (·.preds.contains b)) &&
  (p.blocks[0]?.all (·.preds.isEmpty))

/-- The block `c` makes the closure whose body starts at the block `e`. -/
def Prog.makesClo (p : Prog) (c e : Nat) : Bool :=
  (p.blocks[c]?).any fun blk => blk.instrs.any fun x => decide (p.ops[x]? = some (.mkClosure e))

/-- The block `g` is the entry of the body of a closure. -/
def Prog.bodyEntry (p : Prog) (g : Nat) : Bool := (p.blocks[g]?).any fun blk => blk.clo && blk.preds.isEmpty

/-- Every body that makes the closure whose body starts at the block `e` is only
called: no `defer` runs it, and it does not escape. A body is the blocks after
its entry (`Prog.blocksAfter`). -/
def Prog.madeInCalled (p : Prog) (e : Nat) : Bool :=
  (List.range p.blocks.length).all fun g =>
    !(p.bodyEntry g && (p.makeSites e).any (fun m => (p.blocksAfter g).contains m.1)) ||
      ((p.deferSites g).isEmpty && !p.escapes.contains g)

/-- The closure whose body starts at the block `e` is nested, one level deep: it
is made in the body of another, and only called there, or only deferred there,
or passed on there and neither called nor deferred, in the same body, and its
own body makes, calls and defers no closure. A call of it runs its body and
comes back to the body that called it (`St.back`). A `defer` of it keeps it in
`St.bdefers`, and its body runs when that body returns. One that is passed on
escapes (`Prog.escapes`), and its body may run at any later point, after the
body that made it returned too (`Prog.escMadeIn`). Each body that makes it is
then only called (`Prog.madeInCalled`): the model does not have one made in a
body that is deferred or escapes. A nested closure that is both called and
deferred, or passed on and run there too, is not nested. -/
def Prog.innerOk (p : Prog) (e : Nat) : Bool :=
  (p.makeSites e).all (fun m => p.cloOf m.1) &&
    (if p.escapes.contains e then
      (p.callSites e).isEmpty && (p.deferSites e).isEmpty && p.madeInCalled e
    else (p.callSites e).isEmpty != (p.deferSites e).isEmpty) &&
    (p.callSites e).all (fun c => p.cloOf c.1) && (p.deferSites e).all (fun c => p.cloOf c.1) &&
    (List.range p.blocks.length).any (fun g => p.bodyEntry g &&
      (p.makeSites e ++ p.callSites e ++ p.deferSites e).all fun c => (p.blocksAfter g).contains c.1) &&
    (p.blocksAfter e).all fun c => (p.blocks[c]?).all fun blk => blk.instrs.all fun x =>
      match p.ops[x]? with
      | some (.mkClosure _) | some (.callFn _) | some (.deferFn _) => false
      | _ => true

/-- What the closures of a program must be, for a run to enter the body of one
and come back, and for the memory not to change while it runs.

* The entry of a closure is a block of its body with no block before it, and the
  program calls it, as `closureRunsOf` finds.
* A closure is called, or it is deferred, or it escapes (`Prog.escaping`),
  which a closure that is both called and deferred does. The blocks
  after a `defer` are closed under the blocks they lead to
  (`Prog.afterClosed`), which `Prog.blocksAfter` finds in as many rounds as
  there are blocks.
* A closure that is made, called or deferred in a body is nested
  (`Prog.innerOk`), and one that is passed on there escapes. A body makes no variable and
  stores nothing: the tracer does not look for what a call of a closure writes
  (the known limitation "Stores by a closure"). So a read after a call sees
  what it saw before.
* A block in a body leads only to blocks in a body, and a block of the function
  only to blocks of the function. The entry block of the program is the
  function's. -/
def Prog.wfClo (p : Prog) : Bool :=
  p.ops.all (fun
    | .mkClosure e => (p.blocks[e]?).any fun b => b.clo && b.preds.isEmpty
    | .callFn e => (p.blocks[e]?).any fun b => b.clo && b.preds.isEmpty
    | .deferFn e => (p.blocks[e]?).any fun b => b.clo && b.preds.isEmpty
    | _ => true) &&
  (List.range p.blocks.length).all (fun b =>
    (p.blocks[b]?).all fun blk =>
      !(blk.clo && blk.preds.isEmpty) || p.escaping b ||
        ((p.callSites b).isEmpty != (p.deferSites b).isEmpty)) &&
  (List.range p.blocks.length).all (fun e => (p.deferSites e).all fun site => p.afterClosed site.1) &&
  p.blocks.all (fun blk =>
    blk.succs.all (fun t => (p.blocks[t]?).any (·.clo == blk.clo)) &&
    blk.instrs.all (fun x => match p.ops[x]? with
      | some (.store _ _) => !blk.clo
      | some (.root true) => !blk.clo
      | some (.mkClosure e) => !blk.clo || p.innerOk e
      | some (.callFn e) => !blk.clo || p.innerOk e
      | some (.deferFn e) => !blk.clo || p.innerOk e
      | _ => true)) &&
  (p.blocks[0]?.all (!·.clo))

/-- The instruction `r` is among those of `blk` from the `j`th up to the `i`th,
not included. -/
def Block.makesIn (blk : Block) (r j i : Nat) : Bool := ((blk.instrs.take i).drop j).contains r

def Prog.succsOf (p : Prog) (c : Nat) : List Nat := ((p.blocks[c]?).map (·.succs)).getD []

/-- The block `c` makes the variable `r`. -/
def Prog.blockMakes (p : Prog) (c r : Nat) : Bool := (p.blocks[c]?).any (·.instrs.contains r)

/-- The block of the point `m` makes the variable `r` after `m`. -/
def Prog.makesAfter (p : Prog) (m : Nat × Nat) (r : Nat) : Bool :=
  (p.blocks[m.1]?).any fun blk => blk.makesIn r (m.2 + 1) blk.instrs.length

/-- The blocks that a run enters after the point `m` before it makes the
variable `r` again, in as many rounds as the program has blocks: a path stops
at the block that makes it (`WalkFwd` in `addStoresAfter`, `store.go:2747`). -/
def Prog.fwdBlocks (p : Prog) (m : Nat × Nat) (r : Nat) : List Nat :=
  closeIter (fun c => if p.blockMakes c r then [] else p.succsOf c) (p.blocks.length + 1)
    (if p.makesAfter m r then [] else p.succsOf m.1)

/-- The point `(b, i)` can run after the point `m`, on a path that does not
make the variable `r` again: later in the block of `m`, or in a block that
`fwdBlocks` has, before `r` there. -/
def Prog.fwdPt (p : Prog) (m : Nat × Nat) (r b i : Nat) : Bool :=
  (b == m.1 && decide (m.2 < i) && !(p.blocks[b]?).any (fun blk => blk.makesIn r (m.2 + 1) i)) ||
    ((p.fwdBlocks m r).contains b && !(p.blocks[b]?).any (fun blk => blk.makesIn r 0 i))

/-- `Prog.fwdBlocks m r` has every block that a block before `r` in it leads
to. -/
def Prog.fwdClosed (p : Prog) (m : Nat × Nat) (r : Nat) : Bool :=
  (p.makesAfter m r || (p.succsOf m.1).all (p.fwdBlocks m r).contains) &&
    (p.fwdBlocks m r).all fun c => p.blockMakes c r || (p.succsOf c).all (p.fwdBlocks m r).contains

/-- The calls of the body that starts at `g`, when it makes a nested closure:
where the walk for one that escapes starts (`Prog.escFrom`). The calls of
other bodies are left out, as `Prog.wfEsc` checks each site against every
variable, which costs zlcmodel time on each program it is given. -/
def Prog.lateSites (p : Prog) (g : Nat) : List (Nat × Nat) :=
  if p.bodyEntry g && (List.range p.blocks.length).any (fun e =>
      (p.makeSites e).any fun m => p.cloOf m.1 && (p.blocksAfter g).contains m.1) then
    p.callSites g
  else []

/-- What the closures that escape must be, for the walk of the tracer to find
what each store after one is made leaves: the blocks that follow where it is
made are closed under the blocks they lead to (`Prog.followClosed`), and so
are those it reaches before each variable is made again (`Prog.fwdClosed`). The
same holds after each call of a body that makes a nested closure, where the
walk for a nested closure that escapes starts (`Prog.lateSites`,
`Prog.lateTop`). Each of these is a set that `closeIter` finds in as many
rounds as there are blocks, which a program whose blocks lead only to blocks
it has always meets. -/
def Prog.wfEsc (p : Prog) : Bool :=
  (List.range p.blocks.length).all fun e => (p.makeSites e ++ p.lateSites e).all fun site =>
    p.followClosed site.1 && (List.range p.ops.length).all fun r => p.fwdClosed site r

/-- What the variables must be, for a run to make one that is not declared in a
loop once at most: the blocks that follow the block of each are closed under
the blocks they lead to (`Prog.followClosed`), so a run that has made it is
after it from then on. -/
def Prog.wfLoop (p : Prog) : Bool :=
  (List.range p.ops.length).all fun r =>
    match p.ops[r]?, p.pointOf r with
    | some (.root true), some m => p.followClosed m.1
    | _, _ => true

/-- The blocks that a run enters from the entry before it makes the closure `e`:
a path stops at a block that makes it. -/
def Prog.unmadeBlocks (p : Prog) (e : Nat) : List Nat :=
  closeIter (fun c => if p.makesClo c e then [] else p.succsOf c) (p.blocks.length + 1) [0]

/-- What a `defer` must be, for a run to find the closure it defers
(`Prog.stepIn`): every path from the entry to it makes that closure first.
go/ssa builds such a program, since the `MakeClosure` dominates the `defer`
that uses it. A run that got to the `defer` with no closure made would stop
there, and its later steps would be missing from `Reach`. No proof reads this:
it is checked on each program that zlcmodel is given, so the differential test
holds go/ssa to it. -/
def Prog.wfDefer (p : Prog) : Bool :=
  (List.range p.blocks.length).all fun e => (p.deferSites e).all fun site =>
    !(p.unmadeBlocks e).contains site.1 ||
      (p.blocks[site.1]?).any fun blk => (blk.instrs.take site.2).any fun x => decide (p.ops[x]? = some (.mkClosure e))

def Prog.wf (p : Prog) : Bool := p.wfCore && p.wfMem && p.wfClo && p.wfEsc && p.wfLoop && p.wfDefer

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

/-- A field or element, as a run names it: a field, or the element at an index
that is a number by then. -/
inductive CSel where
  | f (k : Nat)
  | e (k : Nat)
  deriving DecidableEq, Repr

/-- A place in memory that a run reads and writes: the variable it is in, which
instance of it (a variable that a loop declares is a new one on each run of the
loop), and the fields and elements selected from it. -/
structure Loc where
  root : Nat
  obj : Nat
  path : List CSel
  deriving DecidableEq, Repr

/-- What a store left in a place: the value, and the id of the value that was
stored, which is what the tracer follows. -/
structure MemCell where
  loc : Loc
  val : Val
  src : Nat
  deriving DecidableEq, Repr

/-- The last cell that was written at `l`. -/
def lastWrite (mem : List MemCell) (l : Loc) : Option MemCell := mem.find? (·.loc == l)

/-- The instance of the variable `r` that was made last. -/
def instOf (inst : List (Nat × Nat)) (r : Nat) : Option Nat := (inst.find? (·.1 == r)).map (·.2)

/-- Where a run goes on when the closure it is in returns: the block and the
place in it, and the block that block was entered from. -/
structure Frame where
  blk : Nat
  idx : Nat
  prev : Nat
  deriving DecidableEq, Repr

/-- Where a run is: the block and the place in it, the block it came from, what
each instruction gave, in order, and what is in memory. -/
structure St where
  blk : Nat
  idx : Nat
  prev : Nat
  log : Log Val
  /-- What the stores left, the latest first. -/
  mem : List MemCell
  /-- The instance of each variable that is made, the latest first. -/
  inst : List (Nat × Nat)
  /-- The next instance that a variable made will be. -/
  fresh : Nat
  /-- The value of each `Ix.once` variable, which a run is given when it
  starts, as it is given its parameters. -/
  iv : List Nat
  /-- The values of the `Ix.many` indexes, in the order that they are
  computed: each is one that the run is given. -/
  orc : List Nat
  /-- Where the run goes on in the function after the closure that it is in,
  which is none in the function. -/
  ret : Option Frame
  /-- Where the run goes on in the body of a closure after the nested closure
  that it called from there, or that runs at a return of that body because the
  body deferred it (`Prog.innerOk`), which is none elsewhere. A nested closure
  runs none, so there are two frames at most. -/
  back : Option Frame := none
  /-- The `defer` instructions that ran in the body of the closure that the run
  is in, the latest first. When that body returns, the body of each runs in
  turn, and comes back to the return (`St.back`). Empty in the function. A
  nested closure reads the instances that the body that deferred it reads,
  which do not change while that body runs, so none are kept. -/
  bdefers : List Nat := []
  /-- The `defer` instructions that ran, the latest first, each with the
  instances that the closure it defers captured: at the return, the body of
  each runs in turn, as Go runs deferred calls, and reads those. -/
  defers : List (Nat × List (Nat × Nat)) := []
  /-- The closures made, by their `mkClosure` instruction, the latest first,
  each with the instance of each variable that was made last when it was made.
  A closure captures those: a variable that a loop declares is a new one on
  each run of the loop, and a closure made on an earlier run reads its own.
  The body of one that escapes may run at any point of the function after it,
  and a `defer` keeps what the latest closure of its body captured. A nested
  closure that escapes is here from the call of the body that makes it
  (`Prog.escMadeIn`). -/
  esc : List (Nat × List (Nat × Nat)) := []
  /-- The instances that the body of a closure that escaped or was deferred
  reads, while it runs: the ones it captured. None in the function, and in a
  body that a call runs, which reads the variables as they are. -/
  cap : Option (List (Nat × Nat)) := none
  deriving DecidableEq, Repr

/-- The instances that a load reads: the captured ones, in the body of a
closure that escaped or was deferred, or else the latest. -/
def St.einst (s : St) : List (Nat × Nat) := s.cap.getD s.inst

/-- The pointer parameters of a program are there from the start, each in an
instance of its own. -/
def Prog.paramInst (p : Prog) : List (Nat × Nat) :=
  (List.range p.ops.length).filterMap fun (r : Nat) =>
    match p.ops[r]? with
    | some (Op.root false) => some (r, 0)
    | _ => none

/-- Where a run of `p` starts, given the values of its `once` indexes and its
`many` indexes. -/
def Prog.initSt (p : Prog) (iv orc : List Nat) : St :=
  { blk := 0, idx := 0, prev := 0, log := [], mem := [], inst := p.paramInst, fresh := 1, iv, orc, ret := none }

/-- The place in memory that the address `y` names, given the instances and
the values of the indexes, and the values of the `many` indexes it takes. -/
def Prog.evalAddr (p : Prog) (iv : List Nat) (inst : List (Nat × Nat)) :
    Nat → Nat → List Nat → Option (Loc × List Nat)
  | 0, _, _ => none
  | f + 1, y, orc =>
    match p.ops[y]? with
    | some (.root _) => (instOf inst y).map fun o => (({ root := y, obj := o, path := [] } : Loc), orc)
    | some (.fieldAddr b k) =>
      (p.evalAddr iv inst f b orc).map fun r => ({ r.1 with path := r.1.path ++ [.f k] }, r.2)
    | some (.indexAddr b ix) =>
      match p.evalAddr iv inst f b orc with
      | none => none
      | some (l, orc') =>
        match ix with
        | .const k => some ({ l with path := l.path ++ [.e k] }, orc')
        | .once j => some ({ l with path := l.path ++ [.e (iv.getD j 0)] }, orc')
        | .many => some ({ l with path := l.path ++ [.e (orc'.headD 0)] }, orc'.tail)
    | _ => none

/-- A run with the values `log` may enter `bt`: it is no arm of a nil check,
or the value it checks is defined and not nil. -/
def Block.admits (bt : Block) (log : Log Val) : Bool :=
  match bt.nonNil with
  | none => true
  | some v => (lookup log v).any (· != .nil)

/-- The value of the receiver of a call, read from `log`, which a function has none of. -/
def recvVal (log : Log Val) : Option Nat → Option Val
  | none => some Val.nil
  | some r => lookup log r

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

/-- The logs that the instruction `x` can leave, from `log`. A call has the
value that zerolog's source says it gives (`Entry.results`), for the value
the receiver has. One that gives a value of the chain, and that nothing is
known of, gives any. A call that gives none leaves the log. A call with a
receiver nothing was defined for does not run. The instructions that read
and write memory are `Prog.execMem`'s. -/
def Prog.exec (p : Prog) (x : Nat) (log : Log Val) : List (Log Val) :=
  match p.ops[x]? with
  | none => []
  | some .unknown => Val.all.map fun v => log ++ [(x, v)]
  | some .nilConst => [log ++ [(x, .nil)]]
  | some (.phi _) => []
  | some (.litParam _) => []
  | some (.root _) => []
  | some (.fieldAddr _ _) => []
  | some (.indexAddr _ _) => []
  | some (.store _ _) => []
  | some (.load _) => []
  | some (.callFn _) => []
  | some (.deferFn _) => []
  | some (.mkClosure _) => [log]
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

/-- The states that an instruction of memory can leave, from `s`.

* A variable that is made (`root true`) is a new instance, and gives a nil
  event, its zero value, which nothing in it has overwritten yet. It is made
  where the graph has it (`Prog.pointOf`), and nowhere else.
* A store writes the value, in the place that its address names.
* A load gives what the last store to the place left there. A place that
  nothing wrote has the zero value of a variable that is made, and any value
  at all in what a pointer parameter points to, which the caller made.
* A load runs where the graph looks for it (`Prog.pointOf`), and nowhere else. -/
def Prog.execMem (p : Prog) (x : Nat) (s : St) : List St :=
  match p.ops[x]? with
  | some (.root true) =>
    if p.pointOf x = some (s.blk, s.idx) then
      [{ s with log := s.log ++ [(x, .nil)], inst := (x, s.fresh) :: s.inst, fresh := s.fresh + 1 }]
    else []
  | some (.store a v) =>
    match p.evalAddr s.iv s.inst p.ops.length a s.orc, lookup s.log v with
    | some (l, orc'), some w => [{ s with mem := ⟨l, w, v⟩ :: s.mem, orc := orc' }]
    | _, _ => []
  | some (.load a) =>
    if p.pointOf x = some (s.blk, s.idx) then
      match p.evalAddr s.iv s.einst p.ops.length a s.orc with
      | none => []
      | some (l, orc') =>
        match lastWrite s.mem l with
        | some c => [{ s with log := s.log ++ [(x, c.val)], orc := orc' }]
        | none =>
          match p.ops[l.root]? with
          | some (.root true) => [{ s with log := s.log ++ [(x, .nil)], orc := orc' }]
          | _ => Val.all.map fun v => { s with log := s.log ++ [(x, v)], orc := orc' }
    else []
  | _ => []

/-- Whether an instruction is run by `execMem`. -/
def Op.isMem : Op → Bool
  | .root true | .store _ _ | .load _ => true
  | _ => false

/-- The `mkClosure` instructions of the closures that escape that the body of the
closure `g` makes: each in a block of a body after the entry `g`
(`Prog.blocksAfter`). A call of `g` from the function counts each as made. -/
def Prog.escMadeIn (p : Prog) (g : Nat) : List Nat :=
  (List.range p.ops.length).filter fun x =>
    match p.ops[x]? with
    | some (.mkClosure e) => p.escaping e && (p.pointOf x).any (fun m => p.cloOf m.1 && (p.blocksAfter g).contains m.1)
    | _ => false

/-- One step of a run: the next instruction of the block, or, at the end of
it, any block it leads to that it may enter (`Block.admits`), with that
block's Phis. A call of a closure goes to its body, and `ret` keeps the place after the call. A block of a body that has
no successor returns to that place. A `defer` keeps the closure in `defers`,
with the instances that the latest closure made of that body captured: a
`defer` takes the closure that its `mkClosure` made last. At the end of a block
of the function that returns, the body of the latest runs on those instances,
and comes back to the same place, where the next one runs. A run in the
model returns from each call it makes: a panic, which runs the deferred bodies
where it happens, is not a step (`deferredClosure_returns_needed`).

A `defer` with no closure of its body made before it gets stuck. go/ssa never
builds one, since the `MakeClosure` dominates the `defer`, and `Prog.wfDefer`
says so of each program that zlcmodel is given.

In a body, a closure made is nested, and only called or only deferred there
(`Prog.innerOk`): it keeps nothing in `esc`, and a call of it keeps the place
after the call in `back`, and leaves `ret`, where the body that called it
returns to. A `defer` of it keeps it in `bdefers`. At the end of a block of the
body that returns, the body of the latest runs, with `back` at the return, and
comes back there, where the next one runs; then the body returns to `ret`. The
nested body reads the instances that the body that called or deferred it reads
(`St.einst`).

A nested closure that escapes (`Prog.innerOk`) may run after the body that made
it returned, at any point of the function after the call. A call of a body from
the function counts each such closure that the body makes as made there
(`Prog.escMadeIn`), with the instances made last: the body makes no variable,
and reads those. Its body then runs from `Prog.escRuns`, as the body of one
made in the function does, once the run is back in the function. While the
body that made it runs, memory is what it was at the call, as a body stores
nothing, so a run of it there reads what a run right after the call reads. On a
path of the body that does not make it, the run of it is one that the program
does not have, which only makes `silent_sound` say more. -/
def Prog.stepIn (p : Prog) (s : St) : List St :=
  match p.blocks[s.blk]? with
  | none => []
  | some b =>
    match b.instrs[s.idx]? with
    | some x =>
      match p.ops[x]? with
      | some (.callFn e) =>
        if p.pointOf x = some (s.blk, s.idx) then
          match s.ret, s.back with
          | none, _ =>
            [{ s with blk := e, idx := 0, prev := s.blk, ret := some ⟨s.blk, s.idx + 1, s.prev⟩,
                      esc := (p.escMadeIn e).map (fun y => (y, s.inst)) ++ s.esc }]
          | some _, none => [{ s with blk := e, idx := 0, prev := s.blk, back := some ⟨s.blk, s.idx + 1, s.prev⟩ }]
          | some _, some _ => []
        else []
      | some (.deferFn e) =>
        if p.pointOf x = some (s.blk, s.idx) then
          match s.ret, s.back with
          | none, _ =>
            match s.esc.find? (fun c => decide (p.ops[c.1]? = some (.mkClosure e))) with
            | some c => [{ s with idx := s.idx + 1, defers := (x, c.2) :: s.defers }]
            | none => []
          | some _, none => [{ s with idx := s.idx + 1, bdefers := x :: s.bdefers }]
          | some _, some _ => []
        else []
      | some (.mkClosure _) =>
        if p.pointOf x = some (s.blk, s.idx) then
          match s.ret with
          | none => [{ s with idx := s.idx + 1, esc := (x, s.inst) :: s.esc }]
          | some _ => [{ s with idx := s.idx + 1 }]
        else []
      | _ =>
        if (p.ops[x]?).any Op.isMem then
          (p.execMem x s).map fun t => { t with idx := s.idx + 1 }
        else
          (p.exec x s.log).map fun log => { s with idx := s.idx + 1, log }
    | none =>
      if b.succs.isEmpty then
        match s.ret with
        | some f =>
          match s.back with
          | some g => [{ s with blk := g.blk, idx := g.idx, prev := g.prev, back := none }]
          | none =>
            match s.bdefers with
            | d :: rest =>
              match p.ops[d]? with
              | some (.deferFn e) =>
                [{ s with blk := e, idx := 0, prev := s.blk, back := some ⟨s.blk, s.idx, s.prev⟩, bdefers := rest }]
              | _ => []
            | [] => [{ s with blk := f.blk, idx := f.idx, prev := f.prev, ret := none, cap := none }]
        | none =>
          match s.defers with
          | d :: rest =>
            match p.ops[d.1]? with
            | some (.deferFn e) =>
              [{ s with blk := e, idx := 0, prev := s.blk, ret := some ⟨s.blk, s.idx, s.prev⟩,
                        defers := rest, cap := some d.2 }]
            | _ => []
          | [] => []
      else
        b.succs.filterMap fun t =>
          match p.blocks[t]? with
          | some bt =>
            if bt.admits s.log then
              some { s with blk := t, idx := 0, prev := s.blk, log := s.log ++ p.phiEntries bt s.blk s.log }
            else none
          | none => none

/-- The runs of the bodies of the closures made that escape, from a point of
the function: each reads the variables it captured, and comes back to the same
point. -/
def Prog.escRuns (p : Prog) (s : St) : List St :=
  if s.ret = none then
    s.esc.filterMap fun (c : Nat × List (Nat × Nat)) =>
      match p.ops[c.1]? with
      | some (Op.mkClosure e) =>
        if p.escaping e then
          some { s with blk := e, idx := 0, prev := s.blk, ret := some ⟨s.blk, s.idx, s.prev⟩, cap := some c.2 }
        else none
      | _ => none
  else []

/-- One step of a run (`Prog.stepIn`), or, at any point of the function, the
run of the body of a closure that escaped, which a `go` statement or a callee
may start at any time after the closure is made. -/
def Prog.step (p : Prog) (s : St) : List St := p.stepIn s ++ p.escRuns s

/-- Every state a run of `p` can be in, from any values of the indexes. -/
inductive Reach (p : Prog) : St → Prop where
  | init (iv orc : List Nat) : Reach p (p.initSt iv orc)
  | step {s t : St} : Reach p s → t ∈ p.step s → Reach p t

end ZerologLintCtx
