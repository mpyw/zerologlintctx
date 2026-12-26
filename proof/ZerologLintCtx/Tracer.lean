import ZerologLintCtx.Prog

/-!
# The tracer on a program, and what it is worth

`graphOf p` is the graph that `internal/chain/tracing.go` walks for the
program `p`: a node is a value in a trace state, a Phi is a node of its
edges, a call of zerolog is a source or a node of its receiver
(`traceUncached`, `tracing.go:175-210`), and the answer is `Cycle.trace` on
it. `silent_sound` says what a silent terminator is worth, for every run
of the program, whatever its loops.
-/

namespace ZerologLintCtx

open Verdict

/-! ## The guards

Each guard is a choice of the tracer that a bug would reverse. `Guards` names
the choices, so that the tracer without one of them is `nodeOfG` with it
changed, and nothing else. `Guards.real` is the tracer: `nodeOf` is
`nodeOfG Guards.real`, and so is each claim about the tracer here. `Guards.lean`
proves for each guard a program that the tracer without it gets wrong, and
a mutant in `mutants/` seeds the same bug in `internal/chain` under the
differential test, which must catch it. -/

/-- What the tracer decides, and what its trace state says of a call. A
choice that the tracer has but that this part of the model does not vary (a
call it knows nothing of is `no`) is not here. -/
structure Guards where
  /-- `traceState.setsCtx`, `tracing.go:45`: a call gives its value a context. -/
  setsCtx : TraceState → Method → Bool
  /-- `traceState.receiverState`, `tracing.go:67`: where a call's value comes from. -/
  receiverState : TraceState → Method → Option TraceState
  /-- `traceSource` and `traceUncached`: a nil event logs nothing, so it is
  `neutral` on a Phi, and `yes` where a method is called on it or it is
  logged. When false, it is `no` in both. -/
  nilNeutral : Bool
  /-- `traceUncached`, `tracing.go:201-205`: a `Ctx` given a fresh
  `context.Background()` or `TODO()` has no context. When false, it has. -/
  freshNoCtx : Bool
  /-- `traceCommon`, `tracing.go:269-274`: every edge of a Phi must have
  context, so a Phi merges with `all`. When false, with `some`. -/
  phiAll : Bool
  /-- `traceLiteralSource`, `tracing.go:486-496`: the call of a func literal
  that returns its parameter is the argument that call passes.
  When false, it is the parameter, which every call passes an argument for. -/
  litArg : Bool
  /-- `traceArguments`, `tracing.go:436-446`: the parameter of a func literal
  has context when every call passes an argument that has. When false, when
  one does. -/
  argsAll : Bool
  /-- `sel.same`, `place.go:48`: how much of the element `b` a store at the
  element `a` writes. -/
  ixCover : Ix → Ix → Cover
  /-- `stepAt`, `store.go:2387-2400`: what the walk does at a store, given how much
  of the place that the read is of the store writes. A `must` store is the one
  value that the read sees, so the walk ends there. A `may` store is one of
  them, and the walk goes on. A `none` store is not of the place. -/
  coverOf : Cover → Cover
  /-- `stepAt`, `store.go:2385`: a path ends at the declaration of the
  variable. A store before it, which a loop may run again, was to another
  variable. When false, it goes on past it. -/
  allocStops : Bool
  /-- `stepAt`, `store.go:2385`: what the declaration carries is the zero
  value, a nil event, which has nothing to trace: `neutral`. When false, a
  `no`. -/
  zeroNeutral : Bool
  /-- `reachEntry`, `store.go:2337`: a path that gets to the entry of the
  function carries the value the caller passed, which is not known: `no`.
  When false, nothing. -/
  entryUnknown : Bool
  /-- `traceResolved`, `tracing.go:378-386`: every value that a read can see
  must have context, so the stores that reach a read merge with `all`. When
  false, with `some`. -/
  storesAll : Bool
  /-- `yieldFreeVar`, `resolve.go:248`: a variable that a closure captures holds
  what the walk finds from where the closure runs. When false, nothing is known
  of it, as for a closure that is made where it cannot be seen. -/
  capturedKnown : Bool
  /-- `walkToRuns`, `store.go:1932`: a closure that is only called reads what
  reaches each call, where it runs. When false, what reaches where it is made. -/
  atCalls : Bool
  /-- `walkToRuns`, `store.go:1933`: every call counts. When false, the last
  one does. -/
  allCalls : Bool
  /-- `walkToRuns`, `store.go:1928`: a closure that is only deferred reads what
  reaches the returns after each `defer`, where it runs. When false, what
  reaches the `defer`, as for a call there. -/
  deferAtReturns : Bool
  /-- `walkDeferred`, `store.go:1994`: the walk back from a return keeps to the
  paths that pass the `defer`. On a path that skips it, nothing is deferred.
  When false, it takes every path back from the return. -/
  deferThrough : Bool
  /-- `walkEscape` and `addStoresAfter`, `store.go:1839`, `:2736`: a closure that
  escapes reads what reaches where it is made, and every store after that
  point that may write the place. When false, only what reaches where it is
  made. -/
  storesAfter : Bool
  /-- `addStoresAfter`, `store.go:2800`: the stores after a closure that escapes
  are those that a run reaches from it before the variable is made again. A
  store after that is to another variable, which a loop declares again, and
  not the one that the closure captured. When false, every store after it. -/
  loopStops : Bool
  /-- `walkToRuns`, `store.go:1926`: a closure that is deferred reads a variable
  declared in a loop as a closure that escapes does: what reaches where it is
  made, and the stores after that before the variable is made again. Each run
  of the loop defers a closure of its own, which reads the variable of that
  run. When false, it reads it at the returns after the `defer`, as it reads
  any other variable. -/
  loopDefer : Bool
  /-- `reachEntry` and `yieldStored`, `store.go:2325`, `resolve.go:227`: a walk
  for a nested closure (`Prog.innerOk`) that gets back from a call of it, or
  from a return of the body after a `defer` of it, to the entry of the body,
  where the variable is one that body captures in turn, goes on from where
  that body runs. When false, it takes the top of the block of the call or the
  `defer` as the top of a block of the function, where the caller left what
  the variable holds. -/
  nestedRuns : Bool
  /-- `walkToRuns` with `late`, `store.go:1936`: a walk for a nested closure that
  escapes (`Prog.innerOk`), which may run after the body that made it returns,
  goes on from each call of that body with the stores after the call too, as
  for a closure that escapes there (#473). When false, it goes on from each
  call only, as for a read in that body. -/
  lateRuns : Bool

/-- The tracer. -/
def Guards.real : Guards where
  setsCtx := TraceState.setsCtx
  receiverState := TraceState.receiverState
  nilNeutral := true
  freshNoCtx := true
  phiAll := true
  litArg := true
  argsAll := true
  ixCover := Ix.cover
  coverOf := id
  allocStops := true
  zeroNeutral := true
  entryUnknown := true
  storesAll := true
  capturedKnown := true
  atCalls := true
  allCalls := true
  deferAtReturns := true
  deferThrough := true
  storesAfter := true
  loopStops := true
  loopDefer := true
  nestedRuns := true
  lateRuns := true

/-! ## Naming the nodes

A node is a value in a trace state, and a nil event in `traceSource`, which
is neutral there (`tracing.go:232-237`), and that is a node of its own. -/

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

/-- `x` is a call that returns nil, as zerolog's source says: `Event.Discard`
(`event.go:103-109`). -/
def Prog.givesNil (p : Prog) (x : Nat) : Bool :=
  match p.ops[x]? with
  | some (.call ei _ _) => (catalog[ei]?).any (·.effect == .returnsNil)
  | _ => false

/-- The node of the edge `x` of a Phi, traced in `st`: a nil event, or a call
that returns one, is neutral there (`traceSource`). The receiver of a call is
traced as it is (`traceValue`), so a nil event that a method is called on is a
`yes`: it logs nothing, and `neutral` there would be reported. -/
def Prog.edgeNodeG (gd : Guards) (p : Prog) (x : Nat) (st : TraceState) : Nat :=
  nodeId x st (gd.nilNeutral && (p.ops[x]? == some .nilConst || p.givesNil x))

/-- `edgeNodeG` for the tracer. -/
def Prog.edgeNode (p : Prog) (x : Nat) (st : TraceState) : Nat := p.edgeNodeG Guards.real x st


/-! ## What a read of memory can see

`storesReaching`, `store.go:73`, walks the control flow back from a read, and
stops each path at the first store that writes the place (`stepAt`,
`store.go:2381`). What it found is a set, so it is the least solution of one
equation for each block: the stores that a walk from the end of the block finds
are those in the block, as far back as a store that stops it, and then those
that the walks from the ends of the blocks before it find. `Prog.table` is
that solution, found by going round the blocks until nothing is added
(`Prog.stable`). It is `none` when that takes more rounds than there are
places for something to be added in: then the read is a `no`, as it is when
`storesReaching` gives up. The rounds that it is given are free, and every
claim about it holds for any of them. -/

/-- What a walk back from a read can find. -/
inductive Out where
  /-- A store of the value `c`, which the walk met. -/
  | val (c : Nat)
  /-- The declaration of the variable `r`, which a path got to: its zero
  value, a nil event. -/
  | zero (r : Nat)
  /-- The entry of the function, which a path got to with nothing stored: what
  the caller has there. -/
  | unknown
  deriving DecidableEq, Repr

/-- `a` and `b` as one set. -/
def Out.union (a b : List Out) : List Out := a.foldr (fun o acc => if o ∈ acc then acc else o :: acc) b

theorem Out.mem_union {o : Out} {a b : List Out} : o ∈ Out.union a b ↔ o ∈ a ∨ o ∈ b := by
  induction a with
  | nil => simp [Out.union]
  | cons x a ih =>
    unfold Out.union at *
    simp only [List.foldr_cons]
    by_cases h : x ∈ List.foldr (fun o acc => if o ∈ acc then acc else o :: acc) b a
    · simp only [h, ↓reduceIte]
      constructor
      · intro ho; rcases ih.1 ho with h1 | h1
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · exact Or.inr h1
      · intro ho
        rcases ho with ho | ho
        · rcases List.mem_cons.1 ho with rfl | ho
          · exact h
          · exact ih.2 (Or.inl ho)
        · exact ih.2 (Or.inr ho)
    · simp only [h, ↓reduceIte, List.mem_cons]
      constructor
      · rintro (rfl | ho)
        · exact Or.inl (Or.inl rfl)
        · rcases ih.1 ho with h1 | h1
          · exact Or.inl (Or.inr h1)
          · exact Or.inr h1
      · rintro (ho | ho)
        · rcases ho with rfl | ho
          · exact Or.inl rfl
          · exact Or.inr (ih.2 (Or.inl ho))
        · exact Or.inr (ih.2 (Or.inr ho))

/-- What an instruction does to a walk that passes it, going back. -/
inductive Eff where
  | skip
  /-- A store of `c` that may write the place: it is one of what a read sees,
  and the walk goes on. -/
  | may (c : Nat)
  /-- A store of `c` that writes the place on every run: the walk ends. -/
  | must (c : Nat)
  /-- The walk ends, finding `o`. -/
  | stop (o : Out)

/-- What the walk finds, given what it finds from before the instruction. -/
def Eff.apply : Eff → List Out → List Out
  | .skip, s => s
  | .may c, s => Out.union [.val c] s
  | .must c, _ => [.val c]
  | .stop o, _ => [o]

/-- What the instruction `x` does to a walk for the place `P`. -/
def Prog.effG (gd : Guards) (p : Prog) (P : Place) (x : Nat) : Eff :=
  match p.ops[x]? with
  | some (.store a v) =>
    match p.place a with
    | some S =>
      match gd.coverOf (Place.coverWith gd.ixCover S P) with
      | .none => .skip
      | .may => .may v
      | .must => .must v
    | none => .skip
  | some (.root true) => if gd.allocStops && x == P.root then .stop (.zero x) else .skip
  | _ => .skip

/-- What a walk finds that starts `i` instructions into `instrs`, going back
over them to the top of the block, where `rest` is what it finds from there. -/
def Prog.walkFrom (gd : Guards) (p : Prog) (P : Place) (instrs : List Nat) :
    Nat → List Out → List Out
  | 0, rest => rest
  | i + 1, rest =>
    match instrs[i]? with
    | some x => (p.effG gd P x).apply (p.walkFrom gd P instrs i rest)
    | none => p.walkFrom gd P instrs i rest

/-- What a walk finds at the top of a block that a block before it leads to: the
walks from the ends of the blocks before it, or, at the entry of the function,
the value that the caller passed. -/
def Prog.topMain (gd : Guards) (p : Prog) (E : List (List Out)) (b : Nat) : List Out :=
  match p.blocks[b]? with
  | none => []
  | some blk =>
    if blk.preds.isEmpty then (if gd.entryUnknown then [.unknown] else [])
    else blk.preds.foldr (fun q acc => Out.union (E.getD q []) acc) []

/-- Where the walk for the closure that starts at the block `e` begins: where it
is called, each call. -/
def Prog.runSites (gd : Guards) (p : Prog) (e : Nat) : List (Nat × Nat) :=
  if gd.atCalls then
    (if gd.allCalls then p.callSites e else (p.callSites e).getLast?.toList)
  else p.makeSites e

/-- What a walk finds that goes on from the call at `site`, a block and a place
in it: from the top of that block. -/
def Prog.siteOut (gd : Guards) (p : Prog) (P : Place) (E : List (List Out)) (site : Nat × Nat) :
    List Out :=
  match p.blocks[site.1]? with
  | none => []
  | some cb => p.walkFrom gd P cb.instrs site.2 (p.topMain gd E site.1)

/-! ### A deferred closure

A closure that is only deferred runs at each return after the `defer`, and a
read in its body sees what the walk back from the return finds, along the paths
that pass the `defer` (`walkDeferred`, `store.go:1980`). Back from the `defer`,
the walk is the walk of the function. `D` holds, for each block, what the walk
from its end finds along such paths: from the end of the block of the `defer`,
the walk of the function, and from any other block, the walk over it from what
the blocks before it hold that are after the `defer`. A path that gets to the
entry of the function skipped the `defer`, and carries nothing. -/

/-- What a walk that keeps to the paths through a `defer` finds at the top of
`b`: what the blocks before it that are after the `defer` (`F`) hold. -/
def Prog.dTop (p : Prog) (F : List Nat) (D : List (List Out)) (b : Nat) : List Out :=
  match p.blocks[b]? with
  | none => []
  | some blk =>
    blk.preds.foldr (fun q acc => if F.contains q then Out.union (D.getD q []) acc else acc) []

/-- What such a walk finds from the end of `b`, for a `defer` in the block `bd`,
with `F` the blocks after it, and `T` what the walk finds at the top of `bd`. -/
def Prog.dEnd (gd : Guards) (p : Prog) (P : Place) (bd : Nat) (T : List Out) (F : List Nat)
    (D : List (List Out)) (b : Nat) : List Out :=
  match p.blocks[b]? with
  | none => []
  | some blk =>
    if b = bd then p.walkFrom gd P blk.instrs blk.instrs.length T
    else p.walkFrom gd P blk.instrs blk.instrs.length (p.dTop F D b)

def Prog.dStable (gd : Guards) (p : Prog) (P : Place) (bd : Nat) (T : List Out) (F : List Nat)
    (D : List (List Out)) : Bool :=
  (List.range p.blocks.length).all fun b => (p.dEnd gd P bd T F D b).all (· ∈ D.getD b [])

def Prog.dFix (gd : Guards) (p : Prog) (P : Place) (bd : Nat) (T : List Out) (F : List Nat) :
    Nat → List (List Out) → Option (List (List Out))
  | 0, _ => none
  | f + 1, D =>
    if p.dStable gd P bd T F D then some D
    else p.dFix gd P bd T F f ((List.range p.blocks.length).map fun b => Out.union (D.getD b []) (p.dEnd gd P bd T F D b))

/-- What the walks along the paths through a `defer` in the block `bd` find from
the end of each block, where `T` is what the walk finds at the top of `bd`. -/
def Prog.dTable (gd : Guards) (p : Prog) (P : Place) (bd : Nat) (T : List Out) :
    Option (List (List Out)) :=
  p.dFix gd P bd T (p.blocksAfter bd) (p.blocks.length * (p.ops.length + 2) + 2) (List.replicate p.blocks.length [])

/-- What a walk finds at the returns after the `defer` at `site`, where the
closure it defers runs, with `top` what it finds at the top of a block. The
returns are those of the function, or of the body, that the `defer` is in.
Without `deferThrough`, it is the walk from each return. -/
def Prog.deferOut (gd : Guards) (p : Prog) (P : Place) (E : List (List Out)) (top : Nat → List Out)
    (site : Nat × Nat) : List Out :=
  if gd.deferThrough then
    match p.dTable gd P site.1 (top site.1) with
    | some D => (p.returnsAfter site.1).foldr (fun r acc => Out.union (D.getD r []) acc) []
    | none => (p.returnsAfter site.1).foldr (fun r acc => Out.union (E.getD r []) acc) []
  else (p.returnsAfter site.1).foldr (fun r acc => Out.union (E.getD r []) acc) []

/-! ### A closure that escapes

A closure that escapes may run at any point after it is made. A read in its
body sees what reaches where it is made, or what a store after that point
left (`walkEscape`, `addStoresAfter`, `store.go:1839`, `:2736`). A deferred
closure reads a variable declared in a loop the same way (`walkToRuns`,
`store.go:1926`). -/

/-- What the instruction `x` may leave in the place `P`, when it runs after a
closure that escapes is made: the value of a store that may write it
(`addStoreAfter`, `store.go:2824`), or the zero value of the variable when it
is made again. Without `loopStops`, it is what the walk takes after a closure
that escapes. -/
def Prog.leftOf (gd : Guards) (p : Prog) (P : Place) (x : Nat) : List Out :=
  match p.ops[x]? with
  | some (.store a v) =>
    match p.place a with
    | some S => if Place.coverWith gd.ixCover S P = .none then [] else [.val v]
    | none => []
  | some (.root true) => if x = P.root then [.zero x] else []
  | _ => []

/-- What the instructions of the block `b` after the point `m` may leave. -/
def Prog.leftIn (gd : Guards) (p : Prog) (P : Place) (m : Nat × Nat) (b : Nat) : List Out :=
  match p.blocks[b]? with
  | none => []
  | some blk =>
    (List.range blk.instrs.length).foldr (fun i acc =>
      if p.afterPt m b i then
        match blk.instrs[i]? with
        | some x => Out.union (p.leftOf gd P x) acc
        | none => acc
      else acc) []

/-- What the instructions after the point `m` may leave in `P`. -/
def Prog.leftAfter (gd : Guards) (p : Prog) (P : Place) (m : Nat × Nat) : List Out :=
  (List.range p.blocks.length).foldr (fun b acc => Out.union (p.leftIn gd P m b) acc) []

/-- What the store `x` may leave in the place `P` (`addStoreAfter`,
`store.go:2824`). -/
def Prog.leftStore (gd : Guards) (p : Prog) (P : Place) (x : Nat) : List Out :=
  match p.ops[x]? with
  | some (.store a v) =>
    match p.place a with
    | some S => if Place.coverWith gd.ixCover S P = .none then [] else [.val v]
    | none => []
  | _ => []

/-- What the stores of the block `b` that run after the point `m`, before the
variable of `P` is made again, may leave. -/
def Prog.fwdIn (gd : Guards) (p : Prog) (P : Place) (m : Nat × Nat) (b : Nat) : List Out :=
  match p.blocks[b]? with
  | none => []
  | some blk =>
    (List.range blk.instrs.length).foldr (fun i acc =>
      if p.fwdPt m P.root b i then
        match blk.instrs[i]? with
        | some x => Out.union (p.leftStore gd P x) acc
        | none => acc
      else acc) []

/-- What the stores after the point `m` may leave in `P`, before its variable is
made again. -/
def Prog.leftFwd (gd : Guards) (p : Prog) (P : Place) (m : Nat × Nat) : List Out :=
  (List.range p.blocks.length).foldr (fun b acc => Out.union (p.fwdIn gd P m b) acc) []

/-- `Prog.leftFwd`, with `Prog.fwdBlocks` found once and not at each
instruction (`Prog.fwdPt`). zlcmodel runs this one (`Prog.leftFwd_eq_once`):
the table of a program reads `leftFwd` in each round, and finding the blocks
at each instruction took most of the time of the differential test. -/
def Prog.leftFwdOnce (gd : Guards) (p : Prog) (P : Place) (m : Nat × Nat) : List Out :=
  let F := p.fwdBlocks m P.root
  (List.range p.blocks.length).foldr (fun b acc => Out.union
    (match p.blocks[b]? with
      | none => []
      | some blk =>
        (List.range blk.instrs.length).foldr (fun i acc =>
          if (b == m.1 && decide (m.2 < i) && !(p.blocks[b]?).any (fun blk => blk.makesIn P.root (m.2 + 1) i)) ||
              (F.contains b && !(p.blocks[b]?).any (fun blk => blk.makesIn P.root 0 i)) then
            match blk.instrs[i]? with
            | some x => Out.union (p.leftStore gd P x) acc
            | none => acc
          else acc) []) acc) []

theorem Prog.leftFwd_eq_once : @Prog.leftFwd = @Prog.leftFwdOnce := by
  funext gd p P m
  rfl

attribute [csimp] Prog.leftFwd_eq_once

/-- What a read in the body of a closure made at `m` sees, when it escapes: what
the walk from `m` finds, and, with `storesAfter`, what the stores after `m`
left, up to where the variable is made again (`loopStops`). -/
def Prog.escSite (gd : Guards) (p : Prog) (P : Place) (E : List (List Out)) (m : Nat × Nat) :
    List Out :=
  Out.union (p.siteOut gd P E m)
    (if gd.storesAfter then (if gd.loopStops then p.leftFwd gd P m else p.leftAfter gd P m) else [])

/-- What a walk finds that goes on from the call at `site`, from `top` of its
block. -/
def Prog.siteOutW (gd : Guards) (p : Prog) (P : Place) (top : Nat → List Out) (site : Nat × Nat) :
    List Out :=
  match p.blocks[site.1]? with
  | none => []
  | some cb => p.walkFrom gd P cb.instrs site.2 (top site.1)

/-- What a walk finds at the top of the body of a closure that is deferred: at the
returns after each `defer` of it, or, without `deferAtReturns`, where it is
deferred, with `top` what the walk finds at the top of a block. For a variable
declared in a loop (`loopDefer`), and a closure deferred in the function, it is
what the walk for a closure that escapes finds from where the closure is made
(`Prog.escSite`). In a body, the variable is one that the body captures, a
`FreeVar`, which `declaredInLoop` never takes for one declared in a loop. -/
def Prog.deferredOut (gd : Guards) (p : Prog) (P : Place) (E : List (List Out)) (top : Nat → List Out)
    (e : Nat) : List Out :=
  if gd.loopDefer && p.inLoop P.root && (p.deferSites e).any (fun site => !p.cloOf site.1) then
    (p.makeSites e).foldr (fun m acc => Out.union (p.escSite gd P E m) acc) []
  else
    (p.deferSites e).foldr (fun site acc =>
      Out.union (if gd.deferAtReturns then p.deferOut gd P E top site else p.siteOutW gd P top site) acc) []

/-- What a walk for a nested closure that escapes finds when it gets to the top
of the block `b` of the body that made it, from where that body runs: from each
body `g` that has `b` (`Prog.blocksAfter`), what the walk for a closure that
escapes finds from each call of `g` (`lateRuns`): what reaches the call, and
what the stores after it left. The walk from where the nested closure is made
gets to the entry of its body with what it finds there, as a body stores
nothing (`Prog.wfClo`) (`walkEscape`, `reachEntry`, and `walkToRuns` with
`late`, `store.go:1839`, `:2325`, `:1936`). -/
def Prog.lateTop (gd : Guards) (p : Prog) (P : Place) (E : List (List Out)) (b : Nat) : List Out :=
  (List.range p.blocks.length).foldr (fun g acc =>
    if p.bodyEntry g && (p.blocksAfter g).contains b then
      (p.callSites g).foldr (fun cs acc =>
        Out.union (if gd.lateRuns then p.escSite gd P E cs else p.siteOut gd P E cs) acc) acc
    else acc) []

/-- What a read in the body of a closure that escapes sees, from the place `m`
where it is made: in the function, `Prog.escSite`; in a body, `Prog.lateTop`
(`nestedRuns`). -/
def Prog.escSiteAt (gd : Guards) (p : Prog) (P : Place) (E : List (List Out)) (m : Nat × Nat) : List Out :=
  if gd.nestedRuns && p.cloOf m.1 then p.lateTop gd P E m.1 else p.escSite gd P E m

/-- What a walk finds at the top of the body of the closure `e`, when it escapes,
from each place it is made. -/
def Prog.escOut (gd : Guards) (p : Prog) (P : Place) (E : List (List Out)) (e : Nat) : List Out :=
  if p.escaping e then (p.makeSites e).foldr (fun m acc => Out.union (p.escSiteAt gd P E m) acc) []
  else []

/-- What a walk finds at the top of the block `b`, given what the walks from the
ends of the blocks `E` find, where a walk from a call of a closure goes on from
`top` of the block of the call. At the entry of a closure, a variable that it
reads is the one it captures, which holds what the walk from where the closure
runs finds (`yieldFreeVar`, `resolve.go:248`), from the top of the block that
runs it. -/
def Prog.topOfW (gd : Guards) (p : Prog) (P : Place) (E : List (List Out)) (top : Nat → List Out)
    (b : Nat) : List Out :=
  match p.blocks[b]? with
  | none => []
  | some blk =>
    if blk.clo && blk.preds.isEmpty then
      if gd.capturedKnown then
        Out.union ((p.runSites gd b).foldr (fun (site : Nat × Nat) acc => Out.union (p.siteOutW gd P top site) acc) [])
          (Out.union (p.deferredOut gd P E top b) (p.escOut gd P E b))
      else [.unknown]
    else p.topMain gd E b

/-- What a walk finds at the top of the block `b`. The call or `defer` of a
closure is in the function, or, for a nested closure (`Prog.innerOk`), in the
body of a closure that the function runs: there, the top of the block of the
call or the `defer` is `topOfW` with the calls and `defer`s in the function
(`nestedRuns`). That is as deep as `Prog.wfClo` lets a closure be. -/
def Prog.topOf (gd : Guards) (p : Prog) (P : Place) (E : List (List Out)) (b : Nat) : List Out :=
  p.topOfW gd P E (if gd.nestedRuns then p.topOfW gd P E (p.topMain gd E) else p.topMain gd E) b

/-- What a walk finds from the end of `b`. -/
def Prog.endOut (gd : Guards) (p : Prog) (P : Place) (E : List (List Out)) (b : Nat) : List Out :=
  match p.blocks[b]? with
  | none => []
  | some blk => p.walkFrom gd P blk.instrs blk.instrs.length (p.topOf gd P E b)

/-- What a walk finds that starts `i` instructions into the block `b`. -/
def Prog.outAt (gd : Guards) (p : Prog) (P : Place) (E : List (List Out)) (b i : Nat) : List Out :=
  match p.blocks[b]? with
  | none => []
  | some blk => p.walkFrom gd P blk.instrs i (p.topOf gd P E b)

/-- Each block has all that the walk from its end finds. -/
def Prog.stable (gd : Guards) (p : Prog) (P : Place) (E : List (List Out)) : Bool :=
  (List.range p.blocks.length).all fun b => (p.endOut gd P E b).all (· ∈ E.getD b [])

/-- One round: each block takes what the walk from its end finds. -/
def Prog.round (gd : Guards) (p : Prog) (P : Place) (E : List (List Out)) : List (List Out) :=
  (List.range p.blocks.length).map fun b => Out.union (E.getD b []) (p.endOut gd P E b)

def Prog.fixTable (gd : Guards) (p : Prog) (P : Place) :
    Nat → List (List Out) → Option (List (List Out))
  | 0, _ => none
  | f + 1, E => if p.stable gd P E then some E else p.fixTable gd P f (p.round gd P E)

/-- What the walks from the end of each block find, for the place `P`. -/
def Prog.table (gd : Guards) (p : Prog) (P : Place) : Option (List (List Out)) :=
  p.fixTable gd P (p.blocks.length * (p.ops.length + 2) + 2) (List.replicate p.blocks.length [])

theorem Prog.fixTable_stable {gd : Guards} {p : Prog} {P : Place} :
    ∀ (f : Nat) (E E' : List (List Out)), p.fixTable gd P f E = some E' → p.stable gd P E' = true := by
  intro f
  induction f with
  | zero => intro E E' h; simp [Prog.fixTable] at h
  | succ f ih =>
    intro E E' h
    unfold Prog.fixTable at h
    by_cases hs : p.stable gd P E = true
    · simp only [hs, ↓reduceIte, Option.some.injEq] at h
      subst h; exact hs
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
      exact ih _ _ h

/-- What a walk back from the load `x` finds: for the place of its address, from
where it is. It is `none` where there is no place or point, or no table. -/
def Prog.outsAt (gd : Guards) (p : Prog) (x : Nat) : Option (List Out) :=
  match p.ops[x]? with
  | some (.load a) =>
    match p.place a, p.pointOf x with
    | some P, some (b, i) =>
      (p.table gd P).map fun E => p.outAt gd P E b i
    | _, _ => none
  | _ => none

/-- `outsAt` for each instruction, found once for the graph. -/
def Prog.outsTable (gd : Guards) (p : Prog) : List (Option (List Out)) :=
  (List.range p.ops.length).map (p.outsAt gd)

/-- The node of what a walk finds, traced in `st`: the value that a store
left, as an edge of a Phi is; or, for the declaration of a variable, a source
that is `neutral`, its zero value. -/
def Prog.outNode (gd : Guards) (p : Prog) (st : TraceState) : Out → Nat
  | .val c => p.edgeNodeG gd c st
  | .zero r => nodeId r st gd.zeroNeutral
  | .unknown => nodeId 0 st false

/-- `traceUncached`, `tracing.go:175-210`, for a value that is a node, with
the guards `gd`, given what a walk back from each load finds (`Prog.outsTable`).
A load is `traceUnOp`, `tracing.go:343`. -/
def nodeOfT (gd : Guards) (p : Prog) (tbl : List (Option (List Out))) (n : Nat) : Node :=
  let x := owner n
  let st := stateOf n
  let src := n % 2 == 1
  match p.ops[x]? with
  | none => .leaf no
  | some .unknown => .leaf no
  | some .nilConst =>
    if src then .leaf neutral else if gd.nilNeutral ∧ st.typ = .event then .leaf yes else .leaf no
  | some (.call ei recv fresh) =>
    match catalog[ei]? with
    | none => .leaf no
    | some e =>
      if src then .leaf (if e.effect = .returnsNil then neutral else no)
      else if gd.nilNeutral ∧ e.effect = .returnsNil ∧ st.typ = .event then .leaf yes
      else if st ∈ TraceState.states ∧ e.result = st.typ then
        if gd.setsCtx st e.expected then
          .leaf (if gd.freshNoCtx then Verdict.ofBool !fresh else yes)
        else
          match gd.receiverState st e.expected, recv with
          | some st', some r => .phi [nodeId r st' false]
          | _, _ => .leaf no
      else .leaf no
  | some (.phi edges) =>
    if src = false ∧ st ∈ TraceState.states then
      (if gd.phiAll then Node.phi else Node.alt) (edges.map fun c => p.edgeNodeG gd c st)
    else .leaf no
  -- `traceArguments`, `tracing.go:436`: every call must pass one with context
  | some (.litParam args) =>
    if src = false ∧ st ∈ TraceState.states ∧ args ≠ [] then
      (if gd.argsAll then Node.phi else Node.alt) (args.map fun a => nodeId a st false)
    else .leaf no
  -- `traceLiteralSource`, `tracing.go:486-496`: the argument that this call passes
  -- for the parameter that it returns
  | some (.litCall param arg) =>
    if src = false ∧ st ∈ TraceState.states then
      .phi [nodeId (if gd.litArg then arg else param) st false]
    else .leaf no
  | some (.root known) => if src ∧ known then .leaf neutral else .leaf no
  | some (.fieldAddr _ _) => .leaf no
  | some (.indexAddr _ _) => .leaf no
  | some (.store _ _) => .leaf no
  | some (.mkClosure _) => .leaf no
  | some (.callFn _) => .leaf no
  | some (.deferFn _) => .leaf no
  | some (.load _) =>
    if src = false ∧ st ∈ TraceState.states then
      match (tbl[x]?).bind id with
      | some outs =>
        if Out.unknown ∈ outs then .leaf no
        else (if gd.storesAll then Node.phi else Node.alt) (outs.map (p.outNode gd st))
      | none => .leaf no
    else .leaf no

/-- `traceUncached` of the tracer with the guards `gd`. -/
def nodeOfG (gd : Guards) (p : Prog) (n : Nat) : Node := nodeOfT gd p (p.outsTable gd) n

/-- `traceUncached` of the tracer. -/
def nodeOf (p : Prog) (n : Nat) : Node := nodeOfG Guards.real p n

/-- The graph of `p`: a node for each value in each state. -/
def Prog.graphG (gd : Guards) (p : Prog) : Graph :=
  let tbl := p.outsTable gd
  (List.range (p.ops.length * 64)).map (nodeOfT gd p tbl)

/-- The graph of `p` for the tracer. -/
def Prog.graph (p : Prog) : Graph := p.graphG Guards.real

theorem Prog.graph_node (p : Prog) (n : Nat) : p.graph.node n = nodeOf p n := by
  unfold Graph.node Prog.graph Prog.graphG
  by_cases h : n < p.ops.length * 64
  · simp [h, nodeOf, nodeOfG]
  · have hx : p.ops[owner n]? = none := by
      apply List.getElem?_eq_none
      unfold owner
      omega
    simp [h, nodeOf, nodeOfG, nodeOfT, hx]

/-- The tracer merges with `all` only: no node of its graph is an `alt`. -/
theorem nodeOf_ne_alt (p : Prog) (n : Nat) (cs : List Nat) : nodeOf p n ≠ .alt cs := by
  unfold nodeOf nodeOfG nodeOfT
  simp only [Guards.real]
  split <;> (repeat' split) <;> simp

/-- The graph of the tracer is `PhiOnly`, so `Cycle.trace_eq_yes_iff` and
`Cycle.trace_phi_eq` hold for it: the answer for a value is a function of
the sources it reaches, whatever node of a loop the trace enters at (#408). -/
theorem Prog.graph_phiOnly (p : Prog) : p.graph.PhiOnly := fun i cs => by
  rw [Prog.graph_node]
  exact nodeOf_ne_alt p i cs

/-- What the trace answers for the value `x`, which is the receiver of a
terminator: `receiverHasCtx` reads `traceEvent` (`tracing.go:878-881`). -/
def Prog.verdictAtG (gd : Guards) (p : Prog) (x : Nat) : Verdict :=
  trace (p.graphG gd) (p.graphG gd).length [] (nodeId x TraceState.event false)

/-- `verdictAtG` of the tracer. -/
def Prog.verdictAt (p : Prog) (x : Nat) : Verdict := p.verdictAtG Guards.real x

/-- What the tracer answers for a terminator is `yes` exactly when the
sources its receiver reaches include a `yes` and no `no`. -/
theorem Prog.verdictAt_eq_yes_iff (p : Prog) (x : Nat) :
    p.verdictAt x = yes ↔
      (∀ y, Reaches p.graph (nodeId x TraceState.event false) y → p.graph.node y ≠ Node.leaf no) ∧
        ∃ y, Reaches p.graph (nodeId x TraceState.event false) y ∧ p.graph.node y = Node.leaf yes :=
  trace_eq_yes_iff p.graph_phiOnly _

end ZerologLintCtx
