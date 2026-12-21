import ZerologLintCtx.Tracer

/-!
# A `Ctx` call that changes an event in place: the walk of the analyzer

`Event.Ctx` sets the context of the event it runs on, and returns that same
event (zerolog `event.go:499-504`). A call whose result is not used still
gives the event a context:

```go
e := logger.Info()
e.Ctx(ctx)              // sets the context of e
e.Str("k", "v").Msg("x")
```

The trace of `Tracer.lean` reads the chain of the receiver, which has no
`Ctx` call here. The analyzer then looks for the calls that run on the event
in place (`eventCtxSetInPlace`, `internal/chain/event.go:265`). This file is
that walk, as the analyzer does it, for a program of nil events, calls and
Phis: no memory, no closures, no func literals. `TestCtxInPlaceAgreesWithLean`
holds the analyzer to `Prog.silentAt` both ways.

An event is known by its origin, the call that makes it (`eventOrigin`). For
each origin that the receiver can be, the walk goes back from the terminator
over every path that carries it:

* Without context in the chain, every path must pass a `Ctx` call that counts
  for the origin before the origin is made (`ctxRunsBefore`, `event.go:650`).
* With context in the chain, no path may end at a `Ctx` call given a fresh
  context (`freshCtxLastBefore`, `event.go:710`).

A path that takes a Phi edge that is nil, or that is another event, or that has
context of its own, does not carry the origin (`edgeCarries`, `isOther`).

`InPlaceSound.lean` proves what a silent answer is worth, and under which
hypotheses.
-/

namespace ZerologLintCtx

open Verdict

/-! ## The events a value can be -/

/-- The receiver of `x`, when `x` is a call of a method of `Event` that
`Classify` says returns the event it runs on (`returnsSameEvent`,
`callee.go:59`). `stepOf` and `eventOrigin` follow such a call back to its
receiver (`event.go:43`, `:1494`). -/
def Prog.sameRecv (p : Prog) (x : Nat) : Option Nat :=
  match p.ops[x]? with
  | some (.call ei (some r) _) =>
    match catalog[ei]? with
    | some e => if e.expected.recv = .event ∧ e.expected.sameAsRecv = true then some r else none
    | none => none
  | _ => none

/-- `x` is the nil event. -/
def Prog.isNil (p : Prog) (x : Nat) : Bool := p.ops[x]? == some .nilConst

/-- One step back from `v`, as `stepOf` takes it (`event.go:1494`): the
receiver of a method that returns it, or each edge of a Phi but nil. -/
def Prog.evNext (p : Prog) (v : Nat) : List Nat :=
  match p.sameRecv v with
  | some r => [r]
  | none =>
    match p.ops[v]? with
    | some (.phi edges) => edges.filter fun x => !p.isNil x
    | _ => []

/-- `v` is an event of its own, which `stepOf` gives as a source: not nil,
not a Phi, and not a method that returns its receiver. -/
def Prog.isOrigin (p : Prog) (v : Nat) : Bool :=
  (p.sameRecv v).isNone &&
    match p.ops[v]? with
    | some .nilConst => false
    | some (.phi _) => false
    | _ => true

/-- The values that `v` is the same event as, back to its sources, `v`
included: `expand` (`event.go:1363`) fills `values` with them. A path back is
as long as the program at most, so that many rounds find them all, which
`Prog.evClosed` checks. -/
def Prog.evReach (p : Prog) (v : Nat) : List Nat := closeIter p.evNext (p.ops.length + 1) [v]

/-- The events `v` can be (`sourcesOf`, `event.go:1315`). -/
def Prog.sources (p : Prog) (v : Nat) : List Nat := (p.evReach v).filter p.isOrigin

/-- `v`, back through the methods that return their receiver
(`eventOrigin`, `event.go:43`). -/
def Prog.originOf (p : Prog) : Nat → Nat → Nat
  | 0, v => v
  | f + 1, v =>
    match p.sameRecv v with
    | some r => p.originOf f r
    | none => v

/-- The Phi of events that `v` is, back through the methods that return their
receiver (`phiOf`, `event.go:476`): with no memory, `eventOrigin` of `v`, when
it is a Phi. -/
def Prog.phiOf (p : Prog) (v : Nat) : Option Nat :=
  let o := p.originOf p.ops.length v
  match p.ops[o]? with
  | some (.phi _) => some o
  | _ => none

/-- The Phi of events that every edge of the Phi `φ` is, back through the
methods that return their receiver, when it is one Phi for every edge
(`eventIndex.rootOf`, #448). Each run then gives `φ` the event that Phi is
where `φ` takes the edge. A nil edge, or an edge of another event, gives none:

```go
q := e                  // e is a Phi of two events
if cond {
    q = e.Str("k", "v")
}                       // q = Phi(e, e.Str(...)): rootPhi q = e
```
-/
def Prog.rootPhi (p : Prog) (φ : Nat) : Option Nat :=
  match p.ops[φ]? with
  | some (.phi (e :: es)) =>
    match p.phiOf e with
    | some r => if es.all fun x => p.phiOf x == some r then some r else none
    | none => none
  | _ => none

/-- `f` steps of `rootPhi` back from the Phi `φ`, while there is one. -/
def Prog.rootOfF (p : Prog) : Nat → Nat → Nat
  | 0, φ => φ
  | f + 1, φ =>
    match p.rootPhi φ with
    | some r => p.rootOfF f r
    | none => φ

/-- The root of the Phi `φ` (`eventIndex.rootOf`): `rootPhi` back from `φ`
while there is one. Each step goes to a Phi made before, so as many steps as
the program has values find it. Two Phis with one root are the same event on
every run. -/
def Prog.rootOf (p : Prog) (φ : Nat) : Nat := p.rootOfF p.ops.length φ

/-- The closure of `v` under `next`, as `Prog.closedUnder` checks it. -/
def Prog.reach (p : Prog) (next : Nat → List Nat) (v : Nat) : List Nat :=
  closeIter next (p.ops.length + 1) [v]

/-- One step back from `v` that may give nil: the receiver of a method that
returns it, or each edge of a Phi, nil included. -/
def Prog.nilNext (p : Prog) (v : Nat) : List Nat :=
  match p.sameRecv v with
  | some r => [r]
  | none =>
    match p.ops[v]? with
    | some (.phi edges) => edges
    | _ => []

/-- `v` may be a nil event on some run: a nil event, or a call that returns
nil, is one of the values it is back through methods and Phis. -/
def Prog.mayNil (p : Prog) (v : Nat) : Bool :=
  (p.reach p.nilNext v).any fun w => p.isNil w || p.givesNil w

/-- The block that `x` is a Phi or an instruction of. -/
def Prog.defBlk (p : Prog) (x : Nat) : Nat :=
  ((List.range p.blocks.length).find? fun b =>
    (p.blocks[b]?).any fun blk => blk.phis.contains x || blk.instrs.contains x).getD 0

/-- The blocks that a path from the entry gets to without entering `d`. -/
def Prog.reachAvoiding (p : Prog) (d : Nat) : List Nat :=
  closeIter (fun c => (p.succsOf c).filter (· != d)) (p.blocks.length + 1) [0]

/-- Every path from the entry to `b` enters `d`, which is not the entry:
`d` dominates `b`. -/
def Prog.dominates (p : Prog) (d b : Nat) : Bool := d != 0 && !(p.reachAvoiding d).contains b

/-- `v` is not nil in the block `b` by a nil check (`ssaflow.NonNilAt`): a
block that dominates `b` is the arm of a nil check where `v` is not nil
(`Block.nonNil`). The check is on `v` itself: a method that returns its
receiver gives nil on a nil receiver too, but the analyzer does not read a
check through it. -/
def Prog.nonNilAt (p : Prog) (v b : Nat) : Bool :=
  (List.range p.blocks.length).any fun d =>
    (p.blocks[d]?).any (·.nonNil == some v) && p.dominates d b

/-! ## The calls of `Event.Ctx` -/

/-- The receiver of `x`, and whether its context is fresh, when `x` is a call
of `Event.Ctx`: a method of `Event` that `Classify` says sets the context
(`ctxCallOf`, `event.go:1097`). -/
def Prog.ctxCallOf (p : Prog) (x : Nat) : Option (Nat × Bool) :=
  match p.ops[x]? with
  | some (.call ei (some r) fresh) =>
    match catalog[ei]? with
    | some e => if e.expected.kind = .source ∧ e.expected.recv = .event then some (r, fresh) else none
    | none => none
  | _ => none

/-- The calls of `Event.Ctx` of the program (`ctxCallsIn`, `event.go:1074`). -/
def Prog.ctxCalls (p : Prog) : List Nat :=
  (List.range p.ops.length).filter fun x => (p.ctxCallOf x).isSome

/-- What a walk is for: the receiver `r` of the terminator, the origin `a`,
and `inChain`, that the chain of the receiver has context of its own, which
makes it the walk of `freshCtxLastBefore`. `hasCtx` tells whether a value has
context in its own chain (`traceValue`, `tracing.go:880`). `fresh` tells that
a `Ctx` call given a fresh context can run on `a` before the point the walk is
from (`Prog.freshCanRun`). -/
structure WalkFor where
  r : Nat
  a : Nat
  inChain : Bool
  hasCtx : Nat → Bool
  fresh : Bool

/-- What a `Ctx` call does to the origin of a walk (`eventCtxFound`). -/
inductive CtxOn where
  | none
  | set
  | fresh
  deriving DecidableEq, Repr

/-- `counts` (`event.go`), for a walk that carries `c`, of a `Ctx` call in
the block `b`: a call on `rv` counts for `a` when `rv` can be `a`, and on
every run that gets to it is `a`: it is `a` alone and not nil there, or it is
the Phi that `c` is, or a value of its chain, back through methods that
return their receiver (`onCarriedPhi`), or a Phi with the same root as that
one (`Prog.rootOf`, #448). A call on a value that can be another event, or
nil, may write nothing to `a` (#416). A nil check on `rv` rules nil out where
it dominates the call (`Prog.nonNilAt`, #447). With no memory, the analyzer's
other case, a call or a receiver read from memory (`byMemory`), does not
occur. With no origin in a loop, the run a call holds (`onRunOf`) is the only
one. The model leaves out the analyzer's check that the block of the Phi
that `c` is dominates the call, when that Phi is not its own root: the walk
back from a point only carries a Phi where it dominates, and the model has no
walk from a `defer`. -/
def Prog.counts (p : Prog) (rv a c b : Nat) : Bool :=
  let s := p.sources rv
  a ∈ s && ((s == [a] && (!p.mayNil rv || p.nonNilAt rv b)) ||
    match p.phiOf c, p.phiOf rv with
    | some φ, some ψ => p.rootOf φ == p.rootOf ψ
    | _, _ => false)

/-- `ctxCallOn` (`event.go`), for a walk that carries `c` at `x`, and
remembers `m` (`eventPath.set`, `Prog.setPast`): a `Ctx` call given a fresh
context replaces the context of `a` when it can run on `a` (`freshOn`, #416),
as on another Phi that shares `a` with the one `c` is (#431, #438), or runs on
the Phi that the path carries (`onCarried`), unless it runs on `m`
(`undoneBy`, #467): a `Ctx` call given the context in scope on `m` runs after
it on the path, on the same event, and gives it back the context. One given
the context in scope sets it when it counts. -/
def Prog.ctxCallOn (p : Prog) (w : WalkFor) (x c : Nat) (m : Option Nat) : CtxOn :=
  match p.ctxCallOf x with
  | some (rv, true) =>
    if m == some rv then .none
    else if w.a ∈ p.sources rv || ((p.phiOf c).isSome && p.phiOf c == p.phiOf rv) then .fresh else .none
  | some (rv, false) => if p.counts rv w.a c (p.defBlk x) then .set else .none
  | none => .none

/-- What a path remembers before `x`, going back, when it remembers `m` after
it (`carrySet`): the receiver of the first `Ctx` call given the context in
scope after the point, while nothing between makes it again. Such a call at
`x` is the first one. Where `x` makes `m`, the path forgets it: a call before
is on a value made before, which may be another event. -/
def Prog.setPast (p : Prog) (m : Option Nat) (x : Nat) : Option Nat :=
  match p.ctxCallOf x with
  | some (rv, false) => some rv
  | _ => if m == some x then none else m

/-- What a path remembers going on from the top of `b` into a block before
it, when it remembers `m` there: none when `m` is a Phi of `b`, which `b`
makes there. The analyzer visits a Phi as an instruction, which
`Prog.setPast` is for. -/
def Block.clearSet (b : Block) (m : Option Nat) : Option Nat :=
  match m with
  | some v => if b.phis.contains v then none else m
  | none => none

/-! ## The walk back -/

/-- What a path does at an instruction (`ssaflow.WalkStep`). -/
inductive WStep where
  | on
  | stop
  | abort
  deriving DecidableEq, Repr

/-- What the path that carries `c`, and remembers `m`, does at the
instruction `x`. A `Ctx` call that sets the context ends it. One given a fresh
context ends the walk, which is then not good. Where the origin is made, the
walk is not good without context in the chain (`ctxRunsBefore`), and the path
ends with it (`freshCtxLastBefore`). -/
def Prog.visit (p : Prog) (w : WalkFor) (c : Nat) (m : Option Nat) (x : Nat) : WStep :=
  match p.ctxCallOn w x c m with
  | .set => .stop
  | .fresh => .abort
  | .none => if x = w.a then (if w.inChain then .stop else .abort) else .on

/-- The path that carries `c` at the point before the `k`th instruction of
`instrs`, and remembers `m` there, going back: it visits the instructions
before the point, latest first, until one does not go on. `on` when it gets to
the top, with what it remembers there. -/
def Prog.scanDown (p : Prog) (w : WalkFor) (c : Nat) (instrs : List Nat) : Nat → Option Nat → WStep × Option Nat
  | 0, m => (.on, m)
  | k + 1, m =>
    match instrs[k]? with
    | some x =>
      match p.visit w c m x with
      | .on => p.scanDown w c instrs k (p.setPast m x)
      | s => (s, m)
    | none => p.scanDown w c instrs k m

/-- A `Ctx` call given a fresh context can run on `a` before the point before
the `it`th instruction of block `bt` (`freshCallCanRunOn`): the point can run
after the call (`Prog.afterPt`, `runsBeforeLog`). A call that cannot get
there, in a branch that returns or after the point, does not (#446). -/
def Prog.freshCanRun (p : Prog) (a bt it : Nat) : Bool :=
  (List.range p.blocks.length).any fun b =>
    match p.blocks[b]? with
    | none => false
    | some blk =>
      (List.range blk.instrs.length).any fun j =>
        match blk.instrs[j]? with
        | none => false
        | some x =>
          match p.ctxCallOf x with
          | some (y, true) => decide (a ∈ p.sources y) && p.afterPt (b, j) bt it
          | _ => false

/-- `isOther` (`event.go`): the edge `v` is another event than `a`, or has
context of its own. A walk with context in the chain takes an edge that can
only be `a`, or is a Phi that can be `a`, as `a`, with its context replaced.
Context of its own counts only when no fresh `Ctx` call can run on `a` before
the point the walk is from (`WalkFor.fresh`), which may have replaced it
before the edge (#414). -/
def Prog.isOther (p : Prog) (w : WalkFor) (v : Nat) : Bool :=
  let s := p.sources v
  if w.inChain && w.a ∈ s && ((p.phiOf v).isSome || s.length == 1) then false
  else (!s.isEmpty && w.a ∉ s) || (w.hasCtx v && !w.fresh)

/-- `edgeCarries` (`event.go`): a path that carries `c` at the top of `b` goes
on into its `j`th predecessor unless the Phi that `c` is (`phiOf`, `phisOf`)
is one of `b`, and takes there nil, or another event, or one with context of
its own. Another Phi that `c` leads back to gets its value after `c` does, in
a loop, so it says nothing of `c` (#423). -/
def Prog.edgeCarries (p : Prog) (w : WalkFor) (b : Block) (j c : Nat) : Bool :=
  b.phis.all fun φ =>
    p.phiOf c != some φ ||
      match p.ops[φ]? with
      | some (.phi edges) =>
        match edges[j]? with
        | some e => !p.isNil e && !p.isOther w e
        | none => true
      | _ => true

/-- `carriedInto` (`event.go:919`): the path goes on carrying the edge of the
Phi that `c` is, when it is a Phi of `b`, and `c` otherwise. -/
def Prog.carriedInto (p : Prog) (b : Block) (j c : Nat) : Nat :=
  match p.phiOf c with
  | some φ =>
    if b.phis.contains φ then
      match p.ops[φ]? with
      | some (.phi edges) => edges.getD j c
      | _ => c
    else c
  | none => c

/-- Where the path that carries `cm.1`, and remembers `cm.2`, at the point
before the `k`th instruction of block `b` goes: `none` when the walk ends there
not good, and otherwise the blocks it goes on into at their end, each with what
it carries and remembers there. A path that gets to the entry ends good: the
origin is made in the function, and the path does not carry it (`atEntry`). -/
def Prog.itemOut (p : Prog) (w : WalkFor) (b k : Nat) (cm : Nat × Option Nat) :
    Option (List (Nat × (Nat × Option Nat))) :=
  match p.blocks[b]? with
  | none => some []
  | some blk =>
    match p.scanDown w cm.1 blk.instrs k cm.2 with
    | (.abort, _) => none
    | (.stop, _) => some []
    | (.on, m) =>
      some ((List.range blk.preds.length).filterMap fun j =>
        if p.edgeCarries w blk j cm.1 then
          (blk.preds[j]?).map fun q => (q, (p.carriedInto blk j cm.1, blk.clearSet m))
        else none)

/-- The length of block `b`, where a path enters it from a block after it. -/
def Prog.blockLen (p : Prog) (b : Nat) : Nat := ((p.blocks[b]?).map (·.instrs.length)).getD 0

/-- Where the paths from the blocks of `S` go. -/
def Prog.walkNext (p : Prog) (w : WalkFor) (S : List (Nat × (Nat × Option Nat))) :
    List (Nat × (Nat × Option Nat)) :=
  S.flatMap fun bc => ((p.itemOut w bc.1 (p.blockLen bc.1) bc.2).getD [])

/-- `f` rounds of the walk from the blocks of `S`. -/
def Prog.walkIter (p : Prog) (w : WalkFor) :
    Nat → List (Nat × (Nat × Option Nat)) → List (Nat × (Nat × Option Nat))
  | 0, S => S
  | f + 1, S =>
    let S' := S ++ (p.walkNext w S).filter (· ∉ S)
    if S'.length = S.length then S else p.walkIter w f S'

/-- The rounds the walk needs at most: each round that is not the last adds a
block, with a value that a path carries and what it remembers, a value or
none. -/
def Prog.walkFuel (p : Prog) : Nat := p.blocks.length * (p.ops.length + 1) * (p.ops.length + 1) + 1

/-- The blocks the walk from the point before the `k`th instruction of block
`b` enters, each with what the path carries and remembers. -/
def Prog.walkSet (p : Prog) (w : WalkFor) (b k : Nat) : List (Nat × (Nat × Option Nat)) :=
  p.walkIter w p.walkFuel ((p.itemOut w b k (w.r, none)).getD [])

/-- The walk from the point before the `k`th instruction of block `b` is good
(`ssaflow.WalkBackIn` returns true): no path ends it, from that point or from
a block it enters, and every block that a path goes on into is one it has
walked. -/
def Prog.walkGood (p : Prog) (w : WalkFor) (b k : Nat) : Bool :=
  match p.itemOut w b k (w.r, none) with
  | none => false
  | some S0 =>
    let S := p.walkSet w b k
    S0.all (· ∈ S) &&
      S.all fun bc =>
        match p.itemOut w bc.1 (p.blockLen bc.1) bc.2 with
        | none => false
        | some o => o.all (· ∈ S)

/-! ## The answer -/

/-- The receiver of the terminator `t`, a call of a method of `Event`. -/
def Prog.termRecv (p : Prog) (t : Nat) : Option Nat :=
  match p.ops[t]? with
  | some (.call _ (some r) _) => some r
  | _ => none

/-- `closeIter` found all that `next` reaches from each value of the program:
the round after the last adds nothing. -/
def Prog.closedUnder (p : Prog) (next : Nat → List Nat) : Bool :=
  (List.range p.ops.length).all fun v =>
    let l := closeIter next (p.ops.length + 1) [v]
    l.all fun x => (next x).all fun y => l.contains y

/-- `evReach` found all of what each value is the same event as. -/
def Prog.evClosed (p : Prog) : Bool := p.closedUnder p.evNext

/-- What `hasCtx` is for the analyzer: the trace of the value is `yes`. -/
def Prog.hasCtxTable (p : Prog) : Nat → Bool :=
  let tbl := (List.range p.ops.length).map fun v => p.verdictAt v == yes
  fun v => tbl.getD v false

/-- The analyzer's answer for an event read through `r`, at the point before
the `it`th instruction of block `bt`: silent when the event has context there
(`receiverHasCtx`, `tracing.go:878`, and `eventCtxSetInPlace`, `event.go:265`).
With no `Ctx` call on an event in the function, or with context in the chain
and no fresh one, the answer is the trace. Otherwise each origin `r` can be
must pass its walk from the point. -/
def Prog.silentAtPoint (p : Prog) (r bt it : Nat) : Bool :=
  let inChain := p.verdictAt r == yes
  let calls := p.ctxCalls
  if calls.isEmpty || (inChain && !calls.any fun x => (p.ctxCallOf x).any (·.2)) then inChain
  else
    let s := p.sources r
    if s.isEmpty then inChain
    else
      let hasCtx := p.hasCtxTable
      p.evClosed && s.all fun a => p.walkGood ⟨r, a, inChain, hasCtx, p.freshCanRun a bt it⟩ bt it

/-- **The analyzer's answer for the terminator `t`**: `silentAtPoint` for its
receiver, at its own point. -/
def Prog.silentAt (p : Prog) (t : Nat) : Bool :=
  match p.termRecv t, p.pointOf t with
  | some r, some (bt, it) => p.silentAtPoint r bt it
  | _, _ => false

end ZerologLintCtx
