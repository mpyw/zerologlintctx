import ZerologLintCtx.Abstract

/-!
# The abstract domain, run

`Abstract.lean` defines the domain with sets as predicates and the least
fixpoint as the intersection of the pre-fixpoints, which is what the
soundness statement is about and not a program. This file is the same
domain over finite sets, iterated from the bottom state until a sweep
of the flow equations gives nothing new, so that `zlcmodel` can answer
with the abstract verdict of a generated program and the differential
test can hold `internal/abstract` to it (`lean_abstract_test.go`).

Each definition below is the finite form of the definition of the same
name in `Abstract.lean`: `transferExec` of `transfer`, `flowExec` of
`flow`, and so on, over the objects and cells a program can name. The
cells are those of a variable the function makes and of a pointer
parameter, at the paths its addresses name and their prefixes: a cell
outside that set is never read, since a load reads the cell its address
names, and a weak write into it changes no verdict. A state that a
sweep does not change is a pre-fixpoint of `flow` on the part a verdict
reads; that the iteration reaches one is checked here, by returning
`none` past a sweep cap, and the differential test fails on `none`
rather than reading a verdict off a state below the fixpoint. The
relation of the state reached to `abstractStates` is the Park
induction of `AbstractSound.lean`: `abstractStates` is below every
pre-fixpoint. That this finite iteration is the flow equations is by
construction and by the differential test, not by a theorem yet; a bug
seeded in a transfer here is a control in `scripts/controls.sh`, as a
bug seeded in the Go transfer is.

The representation is arrays indexed by id, by cell and by object, and
a sweep updates each point from the states the sweep has already
reached, as a worklist does: the equations over association lists,
recomputed point by point from the previous round alone, do not run a
generated program in the time a test has.
-/

namespace ZerologLintCtx

namespace Abstract

/-- A finite set as a list without repetition, kept in insertion order. -/
def insertSet {α : Type} [DecidableEq α] (a : α) (l : List α) : List α :=
  if a ∈ l then l else a :: l

/-- The union of two finite sets. -/
def unionSet {α : Type} [DecidableEq α] (l m : List α) : List α :=
  if l.isEmpty then m
  else if m.isEmpty then l
  else m.foldl (fun acc a => insertSet a acc) l

/-- Two finite sets hold the same elements. -/
def setEq {α : Type} [DecidableEq α] (l m : List α) : Bool :=
  l.all (· ∈ m) && m.all (· ∈ l)

/-- The abstract state over finite sets: what each value may hold, by
id, what each cell may hold, by the cell's place in `ExecCtx.cells`,
the state of each object, by its place in `ExecCtx.objs`, what each
context value may be, and which values are defined. -/
structure EState where
  vals : Array (List Token)
  cells : Array (List Token)
  prov : Array (List Provenance)
  ctx : Array (List CtxKind)
  defs : Array Bool
  deriving Repr

namespace EState

/-- What the value `x` may hold. -/
def valsOf (s : EState) (x : Nat) : List Token := (s.vals[x]?).getD []

/-- What the context value `x` may be. -/
def ctxOf (s : EState) (x : Nat) : List CtxKind := (s.ctx[x]?).getD []

/-- Whether `x` is defined. -/
def defined (s : EState) (x : Nat) : Bool := (s.defs[x]?).getD false

/-- `s` with the value of `x` replaced, and `x` defined: `AState.setVal`. -/
def setVal (s : EState) (x : Nat) (v : List Token) : EState :=
  { s with vals := s.vals.set! x v, defs := s.defs.set! x true }

/-- `s` with the context value of `x` replaced: `AState.setCtx`. -/
def setCtx (s : EState) (x : Nat) (v : List CtxKind) : EState :=
  { s with ctx := s.ctx.set! x v }

/-- The join of two states is pointwise union: `AState.join`. -/
def join (a b : EState) : EState :=
  { vals := (a.vals.zip b.vals).map fun ab => unionSet ab.1 ab.2,
    cells := (a.cells.zip b.cells).map fun ab => unionSet ab.1 ab.2,
    prov := (a.prov.zip b.prov).map fun ab => unionSet ab.1 ab.2,
    ctx := (a.ctx.zip b.ctx).map fun ab => unionSet ab.1 ab.2,
    defs := (a.defs.zip b.defs).map fun ab => ab.1 || ab.2 }

/-- Two states hold the same sets everywhere a verdict reads. -/
def eq (a b : EState) : Bool :=
  (a.vals.zip b.vals).all (fun ab => setEq ab.1 ab.2) &&
  (a.cells.zip b.cells).all (fun ab => setEq ab.1 ab.2) &&
  (a.prov.zip b.prov).all (fun ab => setEq ab.1 ab.2) &&
  (a.ctx.zip b.ctx).all (fun ab => setEq ab.1 ab.2) &&
  a.defs == b.defs

end EState

/-- What the iteration needs of a program, computed once: its objects,
the cells a load or store can name, its points, and the relations the
transfers read at every sweep — the cells a store to a cell
weak-writes, the objects whose write reaches an object, the strong
store of each address, the origin of each chain, and where each
closure is called, deferred and entered. Computing them once is what
keeps a sweep of the equations cheap enough to run on a generated
program. -/
structure ExecCtx where
  p : Prog
  ops : Array Op
  blocks : Array Block
  objs : Array AObj
  cells : Array ACell
  points : List Point
  weakTargets : Array (List Nat)
  writersOf : Array (List Nat)
  strongStores : Array (Option Nat)
  chainOrigins : Array (Option Nat)
  strongObjects : Array Bool
  entries : List Nat
  bodyBlocksOf : List (Nat × List Nat)
  callPointsOf : List (Nat × List Point)
  deferPointsOf : List (Nat × List Point)
  escapingBlocks : List Nat
  returnBlocks : List Nat
  allBodyBlocks : List Nat
  blockOffsets : Array Nat
  derivedIds : List Nat
  rootCells : Array (List Nat)
  unknownObjs : List (AObj × Nat)

/-- The paths a program's addresses name, and their prefixes. -/
def execPaths (p : Prog) : List (List Sel) :=
  let named := (List.range p.ops.length).filterMap (p.place ·) |>.map (·.path)
  ([] :: named).foldl (fun acc path =>
    (List.range (path.length + 1)).foldl
      (fun acc k => insertSet (path.take k) acc) acc) []

/-- The value associated with `k`, or the default. -/
def assocGetD {α β : Type} [DecidableEq α]
    (l : List (α × β)) (k : α) (d : β) : β :=
  ((l.find? (·.1 == k)).map (·.2)).getD d

/-- The place of an object in `ExecCtx.objs`: a site object is its
instruction, and an unknown object is looked up. An object the program
does not name is past the end, where every state holds nothing. -/
def ExecCtx.objIndex (c : ExecCtx) : AObj → Nat
  | .site x => x
  | o@(.unknown _ _) => assocGetD c.unknownObjs o c.objs.size

/-- The place of a cell in `ExecCtx.cells`, or past the end for a cell
the program does not name. -/
def ExecCtx.cellIndex (c : ExecCtx) (cell : ACell) : Nat :=
  match c.cells.findIdx? (· == cell) with
  | some i => i
  | none => c.cells.size

/-- The bottom state of a program. -/
def ExecCtx.bot (c : ExecCtx) : EState :=
  { vals := Array.replicate c.p.ops.length [],
    cells := Array.replicate c.cells.size [],
    prov := Array.replicate c.objs.size [],
    ctx := Array.replicate c.p.ops.length [],
    defs := Array.replicate c.p.ops.length false }

/-- What the cell `cell` may hold. -/
def ExecCtx.cellsOf (c : ExecCtx) (s : EState) (cell : ACell) :
    List Token :=
  (s.cells[c.cellIndex cell]?).getD []

/-- The context state of the object `o`. -/
def ExecCtx.provOf (c : ExecCtx) (s : EState) (o : AObj) :
    List Provenance :=
  (s.prov[c.objIndex o]?).getD []

/-- `s` with provenances joined into the state of `o`:
`AState.joinProv`. -/
def joinProvExec (c : ExecCtx) (s : EState) (o : AObj)
    (ps : List Provenance) : EState :=
  let i := c.objIndex o
  { s with prov := s.prov.set! i (unionSet ((s.prov[i]?).getD []) ps) }

/-- The context of a program: every site object and the unknown object
of each pointer parameter; the cells of a variable the function makes
and of a pointer parameter, at the paths above. -/
def execCtx (p : Prog) : ExecCtx :=
  let roots := (List.range p.ops.length).filterMap fun x =>
    match p.ops[x]? with
    | some (Op.root true) => some (AObj.site x)
    | some (Op.root false) => some (AObj.unknown x (.other 0))
    | _ => none
  let unknownRoots := roots.filter AObj.isUnknown
  let objs := ((List.range p.ops.length).map AObj.site ++
    unknownRoots).toArray
  let cells := (roots.flatMap fun o =>
    (execPaths p).map fun path => ⟨o, path⟩).toArray
  let entries := closureEntries p
  let cellIndexOf : ACell → Nat := fun cell =>
    match cells.findIdx? (· == cell) with
    | some i => i
    | none => cells.size
  let unknownObjs := unknownRoots.zipIdx.map
    fun oi => (oi.1, p.ops.length + oi.2)
  { p, ops := p.ops.toArray, blocks := p.blocks.toArray, objs, cells,
    points := allPoints p,
    weakTargets := cells.map fun cell =>
      (cells.filter fun q => cellCover p cell q != .none).toList.map
        cellIndexOf,
    writersOf := objs.map fun o =>
      (objs.filter fun o' => o' == o || mayAlias p o' o).toList.map
        fun o' => match o' with
          | .site x => x
          | _ => assocGetD unknownObjs o' objs.size,
    strongStores := ((List.range p.ops.length).map fun a =>
      (strongStore p a).map cellIndexOf).toArray,
    chainOrigins := ((List.range p.ops.length).map
      (chainOrigin p p.ops.length)).toArray,
    strongObjects := ((List.range p.ops.length).map
      (strongObject p)).toArray,
    entries,
    bodyBlocksOf := entries.map fun e => (e, bodyBlocks p e),
    callPointsOf := entries.map fun e =>
      (e, pointsOf p (fun op => op == .callFn e)),
    deferPointsOf := entries.map fun e =>
      (e, pointsOf p (fun op => op == .deferFn e)),
    escapingBlocks :=
      (entries.filter (p.escaping ·)).flatMap (bodyBlocks p),
    returnBlocks := (List.range p.blocks.length).filter fun b =>
      !(p.cloOf b) && (p.succsOf b).isEmpty,
    allBodyBlocks := entries.flatMap (bodyBlocks p),
    blockOffsets := ((List.range p.blocks.length).map fun b =>
      ((List.range b).map fun q => (instrsOf p q).length + 1).foldl
        (· + ·) 0).toArray,
    derivedIds := (List.range p.ops.length).filter fun x =>
      match p.ops[x]? with
      | some (.root _) | some (.fieldAddr _ _) | some (.indexAddr _ _)
      | some (.litParam _) => true
      | _ => false,
    rootCells := ((List.range p.ops.length).map fun x =>
      (cells.filter fun cell => cell.obj == .site x).toList.map
        cellIndexOf).toArray,
    unknownObjs }

/-- Whether the object `o` may have its provenance replaced by an
in-place call on the receiver `r`, from the tables of the context:
`strongProvObject`. -/
def strongProvExec (c : ExecCtx) (r : Nat) : AObj → Bool
  | .site y =>
    (c.chainOrigins[r]?).join == some y &&
      (c.strongObjects[y]?).getD false
  | .unknown _ _ => true

/-- The state at the entry of the function: `initialState`, with the
unknown objects' cells and provenances given explicitly. -/
def initialExec (c : ExecCtx) : EState :=
  { c.bot with
    cells := c.cells.map fun cell =>
      if cell.obj.isUnknown then [Token.unknown] else [],
    prov := c.objs.map fun o =>
      if o.isUnknown then [Provenance.unknown] else [] }

/-- The address tokens a selection from the tokens `v` gives:
`selTokens`. -/
def selTokensExec (v : List Token) (sel : Sel) : List Token :=
  v.foldl (fun acc t => match t with
    | .addr cell => insertSet (.addr ⟨cell.obj, cell.path ++ [sel]⟩) acc
    | .obj o => insertSet (.addr ⟨o, [sel]⟩) acc
    | .unknown => insertSet .unknown acc
    | .nil => insertSet .nil acc) []

/-- The tokens an id that is not an instruction holds: `derivedVals`. -/
def derivedValsExec (c : ExecCtx) (s : EState) (x : Nat) : List Token :=
  match c.ops[x]? with
  | some (.root true) => [.addr ⟨.site x, []⟩]
  | some (.root false) => [.addr ⟨.unknown x (.other 0), []⟩]
  | some (.fieldAddr b k) => selTokensExec (s.valsOf b) (.fld k)
  | some (.indexAddr b ix) => selTokensExec (s.valsOf b) (.elem ix)
  | some (.litParam args) =>
    args.foldl (fun acc a => unionSet acc (s.valsOf a)) []
  | _ => []

/-- Which derived ids are defined: `derivedDefs`. -/
def derivedDefsExec (c : ExecCtx) (s : EState) (x : Nat) : Bool :=
  match c.ops[x]? with
  | some (.root false) => true
  | some (.fieldAddr b _) => s.defined b
  | some (.indexAddr b _) => s.defined b
  | some (.litParam args) => args.any s.defined
  | _ => false

/-- The context values a derived id holds: `derivedCtx`. -/
def derivedCtxExec (c : ExecCtx) (s : EState) (x : Nat) : List CtxKind :=
  match c.ops[x]? with
  | some (.litParam args) =>
    args.foldl (fun acc a => unionSet acc (s.ctxOf a)) []
  | _ => []

/-- The derived part of a state: `derivedState`. -/
def derivedExec (c : ExecCtx) (s : EState) : EState :=
  c.derivedIds.foldl (fun acc x =>
    { acc with
      vals := acc.vals.set! x (derivedValsExec c s x),
      ctx := acc.ctx.set! x (derivedCtxExec c s x),
      defs := acc.defs.set! x (derivedDefsExec c s x) }) c.bot

/-- A state joined with the derived part of another: the derived part
is bottom outside the derived ids, so the join is over those alone. -/
def joinDerivedExec (c : ExecCtx) (base s : EState) : EState :=
  c.derivedIds.foldl (fun acc x =>
    { acc with
      vals := acc.vals.set! x
        (unionSet (acc.valsOf x) (derivedValsExec c s x)),
      ctx := acc.ctx.set! x
        (unionSet (acc.ctxOf x) (derivedCtxExec c s x)),
      defs := acc.defs.set! x (acc.defined x || derivedDefsExec c s x) })
    base

/-- The tokens a state can reach from its defined values, through the
cells their addresses name: `ReachTok`, closed over the finite state. -/
def reachTokExec (c : ExecCtx) (s : EState) : List Token :=
  let start := (List.range s.defs.size).foldl (fun acc v =>
    if s.defined v then unionSet acc (s.valsOf v) else acc) []
  let rec close : Nat → List Token → List Token
    | 0, acc => acc
    | f + 1, acc =>
      let acc' := acc.foldl (fun acc t => match t with
        | .addr cell => unionSet acc (c.cellsOf s cell)
        | _ => acc) acc
      if acc'.length = acc.length then acc else close f acc'
  close (s.cells.size + 2) start

/-- Havoc: `havoc`, over the cells and objects of the program. -/
def havocExec (c : ExecCtx) (s : EState) : EState :=
  let reach := reachTokExec c s
  let targetCells :=
    if reach.contains .unknown then List.range c.cells.size
    else reach.foldl (fun acc t => match t with
      | .addr cell =>
        unionSet acc ((List.range c.cells.size).filter fun i =>
          let q := (c.cells[i]?).getD ⟨.site 0, []⟩
          q.obj == cell.obj || mayAlias c.p cell.obj q.obj)
      | _ => acc) []
  let cells := targetCells.foldl (fun acc i =>
    acc.set! i (unionSet ((acc[i]?).getD []) [.unknown])) s.cells
  let prov := s.prov.mapIdx fun i ps =>
    if reach.contains .unknown ||
        ((c.writersOf[i]?).getD []).any
          (fun j => reach.contains (.obj ((c.objs[j]?).getD (.site 0))))
    then unionSet ps [.unknown] else ps
  { s with cells, prov }

/-- The tokens a load through the address tokens `v` gives:
`loadTokens`. -/
def loadTokensExec (c : ExecCtx) (s : EState) (v : List Token) :
    List Token :=
  v.foldl (fun acc t => match t with
    | .addr cell => unionSet acc (c.cellsOf s cell)
    | .unknown => insertSet .unknown acc
    | .nil => insertSet .unknown acc
    | .obj _ => acc) []

/-- A store of the tokens `v` through the address `a`: `storeTokens`.
The weak write joins `v` into every cell a cell the address may hold
may write; then the strong update, where `strongStore` names a cell
and the address holds that cell's token alone, replaces it. -/
def storeTokensExec (c : ExecCtx) (s : EState) (a : Nat)
    (v : List Token) : EState :=
  let addr := s.valsOf a
  let targetCells :=
    if addr.contains .unknown || addr.contains .nil then
      List.range c.cells.size
    else addr.foldl (fun acc t => match t with
      | .addr cell =>
        unionSet acc ((c.weakTargets[c.cellIndex cell]?).getD [])
      | _ => acc) []
  let weakCells := targetCells.foldl (fun acc i =>
    acc.set! i (unionSet ((acc[i]?).getD []) v)) s.cells
  let weak : EState := { s with cells := weakCells }
  match (c.strongStores[a]?).join with
  | some i =>
    if setEq addr [.addr ((c.cells[i]?).getD ⟨.site 0, []⟩)] then
      { weak with cells := weak.cells.set! i v }
    else weak
  | none => weak

/-- The state of a copy that drops the context slot, as a list:
`dropProvs`. -/
def dropProvsExec (ps : List Provenance) : List Provenance :=
  (if ps.contains .stored || ps.contains .unknown then [.stored] else []) ++
  (if ps.contains .none || ps.contains .event || ps.contains .context ||
      ps.contains .fresh || ps.contains .unknown then [.none] else []) ++
  (if ps.contains .disabled then [.disabled] else [])

/-- The state of the new object a `Ctx` call that returns a copy
makes, as a list: `setCtxProvs`. -/
def setCtxProvsExec (src : Provenance) (ctx : List CtxKind)
    (ps : List Provenance) : List Provenance :=
  if ps.isEmpty then []
  else (if ctx.contains .other then [src] else []) ++
    (if ctx.contains .fresh then [.fresh] else []) ++
    (if ps.contains .stored then [.stored] else [])

/-- The provenances an in-place `Ctx` call joins, as a list:
`addCtxProvs`. -/
def addCtxProvsExec (src : Provenance) (ctx : List CtxKind) :
    List Provenance :=
  (if ctx.contains .other then [src] else []) ++
  (if ctx.contains .fresh then [.fresh] else [])

/-- The state a call makes its result object in, as a list:
`derivedProvs`. -/
def derivedProvsExec (e : Entry) (ctx : List CtxKind)
    (ps : List Provenance) : List Provenance :=
  match e.effect with
  | .copiesSlot => ps
  | .dropsSlot => dropProvsExec ps
  | .setsSlot false => setCtxProvsExec (provOfSource e.recv) ctx ps
  | .emptySlot => [.none]
  | .fromGlobal => [.unknown]
  | .returnsStored =>
    (if ctx.contains .other then [.stored] else []) ++
    (if ctx.contains .fresh then [.fresh] else [])
  | _ => []

/-- The context value the `fresh` flag stands for, as a list:
`ctxOfBool`. -/
def ctxList (fresh : Bool) : List CtxKind :=
  [if fresh then .fresh else .other]

/-- The cells of the object a call at `x` makes join nil, the zero
value of each field: the cell part of `callTransfer`'s object-making
cases. -/
def joinSiteCellsExec (c : ExecCtx) (s : EState) (x : Nat) : EState :=
  let cells' := ((c.rootCells[x]?).getD []).foldl
    (fun acc i => acc.set! i (unionSet ((acc[i]?).getD []) [.nil]))
    s.cells
  { s with cells := cells' }

/-- The transfer of a zerolog call: `callTransfer`, case by case. The
provenance write of an in-place call is over every object of the
program: replaced where the receiver must hold that object alone and
`strongProvObject` allows it, joined into the receiver's objects and
their may-aliases otherwise. -/
def callTransferExec (c : ExecCtx) (s : EState) (x : Nat) (e : Entry)
    (recv : Option Nat) (ctx : List CtxKind) : EState :=
    match recv, e.recv with
  | none, .none =>
    if makesObject e then
      (joinProvExec c (joinSiteCellsExec c s x)
        (.site x) (derivedProvsExec e ctx [])).setVal x
        [.obj (.site x)]
    else if e.result = .none then s.setVal x []
    else s.setVal x [.unknown]
  | none, _ => (havocExec c s).setVal x [.unknown]
  | some r, _ =>
    let rv := s.valsOf r
    -- The objects the receiver may hold, and those they may alias.
    let written : Nat → Bool := fun i =>
      rv.contains .unknown ||
      ((c.writersOf[i]?).getD []).any
        (fun j => rv.contains (.obj ((c.objs[j]?).getD (.site 0))))
    let writeProv (strong : List Provenance) (joined : List Provenance) :
        EState :=
      { s with prov := s.prov.mapIdx fun i ps =>
          let o := (c.objs[i]?).getD (.site 0)
          if strongProvExec c r o && setEq rv [.obj o] then strong
          else if written i then unionSet ps joined
          else ps }
    match e.effect with
    | .writes | .logsDirectly => s.setVal x []
    | .returnsSelf => s.setVal x rv
    | .setsSlot true =>
      let joined := addCtxProvsExec (provOfSource e.recv) ctx
      let weak := writeProv [] joined
      ({ weak with prov := weak.prov.mapIdx fun i ps =>
          let o := (c.objs[i]?).getD (.site 0)
          if strongProvExec c r o && setEq rv [.obj o] then
            setCtxProvsExec (provOfSource e.recv) ctx ((s.prov[i]?).getD [])
          else ps } : EState).setVal x rv
    | .returnsNil =>
      (writeProv (if rv.isEmpty then [] else [.disabled])
        [.disabled]).setVal x (if rv.isEmpty then [] else [.nil])
    | .updatesInPlace =>
      ({ s with prov := s.prov.mapIdx fun i ps =>
          if written i then unionSet ps [.unknown] else ps } :
        EState).setVal x []
    | .unrelated =>
      if e.result = .none then s.setVal x []
      else s.setVal x (if rv.isEmpty then [] else [.unknown])
    | _ =>
      let derived : List Provenance :=
        rv.foldl (fun acc t => match t with
          | .obj o => unionSet acc
              (derivedProvsExec e ctx (c.provOf s o))
          | .unknown => unionSet acc
              (derivedProvsExec e ctx [.unknown])
          | .nil => if e.result != .event then insertSet .unknown acc else acc
          | .addr _ => if e.result != .event then insertSet .unknown acc else acc) []
      let result : List Token :=
        (if rv.any (fun t => match t with
            | .obj _ => true
            | .unknown => true
            | .nil => e.result != .event
            | .addr _ => e.result != .event)
         then [.obj (.site x)] else []) ++
        (if (rv.contains .nil || rv.contains .unknown) &&
            e.result == .event then [.nil] else []) ++
        (if rv.any (fun t => match t with | .addr _ => true | _ => false)
         then [.unknown] else [])
      (joinProvExec c (joinSiteCellsExec c s x)
        (.site x) derived).setVal x result

/-- The transfer of one instruction: `transfer`. -/
def transferExec (c : ExecCtx) (s : EState) (x : Nat) : EState :=
  match c.ops[x]? with
  | some .unknown =>
    ((havocExec c s).setVal x [.unknown]).setCtx x [.other]
  | some .nilConst => s.setVal x [.nil]
  | some (.call ei recv fresh) =>
    match catalog[ei]? with
    | some e => callTransferExec c s x e recv (ctxList fresh)
    | none => (havocExec c s).setVal x [.unknown]
  | some (.litCall param arg) =>
    { s.setVal x (s.valsOf arg) with
      vals := (s.setVal x (s.valsOf arg)).vals.set! param (s.valsOf arg),
      ctx := s.ctx.set! param (s.ctxOf arg),
      defs := (s.defs.set! x true).set! param true }
  | some (.root true) =>
    let cells' := ((c.rootCells[x]?).getD []).foldl
      (fun acc i => acc.set! i (unionSet ((acc[i]?).getD []) [.nil]))
      s.cells
    ({ s with cells := cells' } : EState).setVal x
      [.addr ⟨.site x, []⟩]
  | some (.store a v) =>
    { storeTokensExec c s a (s.valsOf v) with
      defs := s.defs.set! x true }
  | some (.load a) =>
    (s.setVal x (loadTokensExec c s (s.valsOf a))).setCtx x [.other]
  | some (.mkClosure _) => s.setVal x [.obj (.site x)]
  | some _ => { s with defs := s.defs.set! x true }
  | none => s

/-- The state at the exit of block `q`, carried along the edge into
block `b`: `enterBlock`. -/
def enterBlockExec (c : ExecCtx) (q b : Nat) (s : EState) : EState :=
  match c.blocks[b]? with
  | none => c.bot
  | some blk =>
    blk.phis.foldl (fun acc y =>
      let edge := match c.ops[y]? with
        | some (.phi edges) => edges[blk.preds.idxOf q]?
        | _ => none
      { acc with
        vals := acc.vals.set! y
          (match edge with | some e => s.valsOf e | none => []),
        ctx := acc.ctx.set! y
          (match edge with | some e => s.ctxOf e | none => []),
        defs := acc.defs.set! y
          (match edge with | some e => s.defined e | none => false) }) s

/-- The join of the exit states of a list of blocks: `exitsJoin`. -/
def exitsJoinExec (c : ExecCtx) (X : Point → EState) (bs : List Nat) :
    EState :=
  match bs with
  | [] => c.bot
  | b :: bs =>
    bs.foldl (fun acc b => acc.join (X (exitPoint c.p b)))
      (X (exitPoint c.p b))

/-- What one sweep of the equations shares between its points: the
writes of the escaping bodies, the entry state of each closure body,
and the exit state of each body. Each is a join over points, computed
once a sweep rather than at every point that reads it. -/
structure RoundCtx where
  escapingWrites : EState
  entryOf : List (Nat × EState)
  bodyExitsOf : List (Nat × EState)

/-- The state a closure body is entered with: `closureEntryState`.
The deferred and escaping joins are the sweep's, shared between the
entries. -/
def closureEntryExec (c : ExecCtx) (X : Point → EState)
    (deferredJoin allJoin : EState) (e : Nat) : EState :=
  let called := match assocGetD c.callPointsOf e [] with
    | [] => c.bot
    | pt :: pts => pts.foldl (fun acc pt => acc.join (X pt)) (X pt)
  let base :=
    if (assocGetD c.deferPointsOf e []).isEmpty then called
    else called.join deferredJoin
  if c.p.escaping e then base.join allJoin else base

/-- The shared joins of one sweep. -/
def roundCtx (c : ExecCtx) (X : Point → EState) : RoundCtx :=
  let deferredJoin :=
    if c.entries.any (fun e =>
        !(assocGetD c.deferPointsOf e []).isEmpty) then
      (exitsJoinExec c X c.returnBlocks).join
        (exitsJoinExec c X c.allBodyBlocks)
    else c.bot
  let allJoin :=
    if c.entries.any c.p.escaping then
      match c.points with
      | [] => c.bot
      | pt :: pts => pts.foldl (fun acc pt => acc.join (X pt)) (X pt)
    else c.bot
  { escapingWrites := exitsJoinExec c X c.escapingBlocks,
    entryOf := c.entries.map fun e =>
      (e, closureEntryExec c X deferredJoin allJoin e),
    bodyExitsOf := c.entries.map fun e =>
      (e, exitsJoinExec c X (assocGetD c.bodyBlocksOf e [])) }

/-- One round of the flow equations at a point: `flow`. -/
def flowExec (c : ExecCtx) (rc : RoundCtx) (X : Point → EState)
    (pt : Point) : EState :=
  let sequential : EState :=
    match pt with
    | (_, 0) => c.bot
    | (b, i + 1) =>
      match (instrsOf c.p b)[i]? with
      | some x =>
        let after := transferExec c (X (b, i)) x
        match c.ops[x]? with
        | some (.callFn e) =>
          after.join (assocGetD rc.bodyExitsOf e c.bot)
        | _ => after
      | none => c.bot
  let entry : EState :=
    match pt with
    | (b, 0) =>
      let edges := (((c.blocks[b]?).map (·.preds)).getD []).foldl
        (fun acc q => acc.join (enterBlockExec c q b (X (exitPoint c.p q))))
        c.bot
      if c.entries.contains b then
        edges.join (assocGetD rc.entryOf b c.bot)
      else edges
    | _ => c.bot
  let base := joinDerivedExec c
    (sequential.join rc.escapingWrites) (X pt)
  let base := if pt = (0, 0) then base.join (initialExec c) else base
  match pt with
  | (_, 0) => base.join entry
  | _ => base

/-- The abstract states of a program, iterated from the bottom state
in sweeps over the points in order, each point read from the states
the sweep has reached, joining each sweep into the states reached so
far, until a sweep adds nothing, or `none` past the sweep cap. The
join is what makes the iteration settle: a strong update is not
monotone, and the equations alone can oscillate between the token a
store replaces and the token a weak write joins back, where the
joined state is a pre-fixpoint either way. The price is the precision
a strong update would have kept across sweeps, which the differential
test measures against the Go worklist. The cap is a guard against a
broken finiteness argument, as the Go round cap is: past it there is
no verdict, rather than a verdict on a state below the fixpoint. -/
def abstractStatesExec (p : Prog) :
    Option (ExecCtx × (Point → EState)) :=
  let c := execCtx p
  let lookup : Array EState → Point → EState := fun states pt =>
    (states[((c.blockOffsets[pt.1]?).getD 0) + pt.2]?).getD c.bot
  let rec iterate : Nat → Array EState → Option (Array EState)
    | 0, _ => none
    | f + 1, states =>
      let rc := roundCtx c (lookup states)
      let swept := c.points.foldl (fun acc pt =>
        acc.set! (((c.blockOffsets[pt.1]?).getD 0) + pt.2)
          (flowExec c rc (lookup acc) pt)) states
      let states' := (states.zip swept).map fun ab => ab.1.join ab.2
      if (states.zip states').all (fun ab => EState.eq ab.1 ab.2) then
        some states'
      else iterate f states'
  (iterate (200 + 20 * (p.ops.length + p.blocks.length))
    (Array.replicate c.points.length c.bot)).map
    fun states => (c, lookup states)

/-- A token is silent in a finite state: `TokenSilent`. -/
def tokenSilentExec (c : ExecCtx) (s : EState) : Token → Bool
  | .nil => true
  | .obj o =>
    let ps := c.provOf s o
    (ps.contains .event || ps.contains .context || ps.contains .stored) &&
      !ps.contains .none && !ps.contains .fresh &&
      !ps.contains .disabled && !ps.contains .unknown ||
    ps.contains .disabled && !ps.contains .none && !ps.contains .event &&
      !ps.contains .context && !ps.contains .stored &&
      !ps.contains .fresh && !ps.contains .unknown
  | .addr _ => false
  | .unknown => false

/-- A terminator on the receiver `r` is silent in a finite state:
`Silent`. -/
def silentExec (c : ExecCtx) (s : EState) (r : Nat) : Bool :=
  (s.valsOf r).all (tokenSilentExec c s)

/-- The terminator call `x` is silent in the iterated abstract state
at its point, or `none` when the iteration does not settle or `x` is
not a call with a receiver. -/
def silentAtExec (p : Prog) (x : Nat) : Option Bool :=
  match abstractStatesExec p, p.pointOf x, p.ops[x]? with
  | some (c, X), some (b, i), some (.call _ (some r) _) =>
    some (silentExec c (X (b, i)) r)
  | _, _, _ => none

end Abstract

end ZerologLintCtx
