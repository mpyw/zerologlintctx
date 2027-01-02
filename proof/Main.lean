import Lean.Data.Json
import ZerologLintCtx

/-!
The model as a program, for the differential tests in the Go packages.
Each line on stdin is a JSON object naming a function and its arguments.
Each line on stdout is that function's result, as JSON.
-/

open Lean (Json ToJson toJson)
open ZerologLintCtx

def verdictOf : String → Except String Verdict
  | "neutral" => .ok .neutral
  | "yes" => .ok .yes
  | "no" => .ok .no
  | other => .error s!"unknown verdict {other}"

def verdictName : Verdict → String
  | .neutral => "neutral"
  | .yes => "yes"
  | .no => "no"

def ztypeOf : String → Except String ZType
  | "none" => .ok .none
  | "event" => .ok .event
  | "logger" => .ok .logger
  | "context" => .ok .context
  | other => .error s!"unknown type {other}"

def ztypeName : ZType → String
  | .none => "none"
  | .event => "event"
  | .logger => "logger"
  | .context => "context"

def kindOf : String → Except String Kind
  | "other" => .ok .other
  | "source" => .ok .source
  | "handoff" => .ok .handoff
  | "chain" => .ok .chain
  | "terminator" => .ok .terminator
  | "directLog" => .ok .directLog
  | "inPlaceUpdate" => .ok .inPlaceUpdate
  | "nil" => .ok .nil
  | other => .error s!"unknown kind {other}"

def kindName : Kind → String
  | .other => "other"
  | .source => "source"
  | .handoff => "handoff"
  | .chain => "chain"
  | .terminator => "terminator"
  | .directLog => "directLog"
  | .inPlaceUpdate => "inPlaceUpdate"
  | .nil => "nil"

def pkgName : Pkg → String
  | .zerolog => "zerolog"
  | .log => "log"

/-- Sources as the bits Go keeps, which must be below 8. -/
def sourcesOf (j : Json) (k : String) : Except String Sources := do
  let n ← j.getObjValAs? Nat k
  unless n < 8 do throw s!"{k} is not a set of sources: {n}"
  return Sources.ofNat n

def methodOf (j : Json) : Except String Method := do
  return {
    kind := ← kindOf (← j.getObjValAs? String "kind"),
    recv := ← ztypeOf (← j.getObjValAs? String "recv"),
    result := ← ztypeOf (← j.getObjValAs? String "result"),
    keeps := ← sourcesOf j "keeps",
    sameAsRecv := ← j.getObjValAs? Bool "same",
    source := ← sourcesOf j "source" }

def methodJson (m : Method) : List (String × Json) :=
  [("kind", toJson (kindName m.kind)), ("recv", toJson (ztypeName m.recv)),
   ("result", toJson (ztypeName m.result)),
   ("keeps", toJson m.keeps.toNat), ("same", toJson m.sameAsRecv), ("source", toJson m.source.toNat)]

def stateOf (j : Json) : Except String TraceState := do
  return { typ := ← ztypeOf (← j.getObjValAs? String "typ"), accepts := ← sourcesOf j "accepts" }

def verdictList (j : Json) (k : String) : Except String (List Verdict) := do
  (← j.getObjValAs? (List String) k).mapM verdictOf

def effectName : Effect → String
  | .writes => "writes"
  | .logsDirectly => "logsDirectly"
  | .returnsSelf => "returnsSelf"
  | .copiesSlot => "copiesSlot"
  | .setsSlot _ => "setsSlot"
  | .dropsSlot => "dropsSlot"
  | .returnsStored => "returnsStored"
  | .emptySlot => "emptySlot"
  | .fromGlobal => "fromGlobal"
  | .returnsNil => "returnsNil"
  | .updatesInPlace => "updatesInPlace"
  | .unrelated => "unrelated"

def entryJson (e : Entry) : Json :=
  Json.mkObj ([("pkg", toJson (pkgName e.pkg)), ("recv", toJson (ztypeName e.recv)),
    ("name", toJson e.name), ("src", toJson e.src), ("result", toJson (ztypeName e.result)),
    ("effect", toJson (effectName e.effect))]
    ++ methodJson e.expected)

/-- A node of a graph: `kind` is `leaf`, with its `verdict`, or `phi`, with
its `edges`, the ids of the nodes it is made of. -/
def nodeOf (j : Json) : Except String Node := do
  match (← j.getObjValAs? String "kind") with
  | "leaf" => return .leaf (← verdictOf (← j.getObjValAs? String "verdict"))
  | "phi" => return .phi (← j.getObjValAs? (List Nat) "edges")
  | other => throw s!"unknown node kind {other}"

/-- An instruction of a program: `op` is `unknown`, `nil`, `call` with its
catalog `entry`, `recv` (an id, or null) and `fresh`, `phi` with its `edges`,
`litParam`, `litCall`, or one of memory: `root` (`known`), `fieldAddr` and
`indexAddr` (a `base` address, the field `k` or the index `ix` of kind `const`,
`once` or `many` and its number `n`), `store` (`addr`, `val`) and `load`
(`addr`); or of a closure: `mkClosure`, `callFn` and `deferFn`, each with the
block its body starts at (`target`). -/
def opOf (j : Json) : Except String Op := do
  match (← j.getObjValAs? String "op") with
  | "unknown" => return .unknown
  | "nil" => return .nilConst
  | "call" =>
    let recv ← match j.getObjVal? "recv" with
      | .ok .null => pure none
      | .ok r => pure (some (← (Json.getNat? r)))
      | .error _ => pure none
    return .call (← j.getObjValAs? Nat "entry") recv (← j.getObjValAs? Bool "fresh")
  | "phi" => return .phi (← j.getObjValAs? (List Nat) "edges")
  | "litParam" => return .litParam (← j.getObjValAs? (List Nat) "edges")
  | "litCall" => return .litCall (← j.getObjValAs? Nat "param") (← j.getObjValAs? Nat "arg")
  | "root" => return .root (← j.getObjValAs? Bool "known")
  | "fieldAddr" => return .fieldAddr (← j.getObjValAs? Nat "base") (← j.getObjValAs? Nat "k")
  | "indexAddr" =>
    let ix ← match (← j.getObjValAs? String "ix") with
      | "const" => pure (Ix.const (← j.getObjValAs? Nat "n"))
      | "once" => pure (Ix.once (← j.getObjValAs? Nat "n"))
      | "many" => pure Ix.many
      | other => throw s!"unknown index {other}"
    return .indexAddr (← j.getObjValAs? Nat "base") ix
  | "store" => return .store (← j.getObjValAs? Nat "addr") (← j.getObjValAs? Nat "val")
  | "load" => return .load (← j.getObjValAs? Nat "addr")
  | "mkClosure" => return .mkClosure (← j.getObjValAs? Nat "target")
  | "callFn" => return .callFn (← j.getObjValAs? Nat "target")
  | "deferFn" => return .deferFn (← j.getObjValAs? Nat "target")
  | other => throw s!"unknown op {other}"

/-- A block. `nonNil`, when there, is the value whose nil check the block is
the arm of where it is not nil (`Block.nonNil`). -/
def blockOf (j : Json) : Except String Block := do
  let nonNil ← match j.getObjValAs? Nat "nonNil" with
    | .ok v => pure (some v)
    | .error _ => pure none
  return { preds := ← j.getObjValAs? (List Nat) "preds", phis := ← j.getObjValAs? (List Nat) "phis",
           instrs := ← j.getObjValAs? (List Nat) "instrs", succs := ← j.getObjValAs? (List Nat) "succs",
           clo := ← j.getObjValAs? Bool "clo", nonNil }

/-- A program: its `ops` by id, its `blocks`, the closures that escape
(`escapes`, by the block their body starts at), and `terms`, the ids of the
receivers of its terminators. -/
def progOf (j : Json) : Except String Prog := do
  let ops ← (← j.getObjValAs? (List Json) "ops").mapM opOf
  let blocks ← (← j.getObjValAs? (List Json) "blocks").mapM blockOf
  let escapes ← match j.getObjValAs? (List Nat) "escapes" with
    | .ok l => pure l
    | .error _ => pure []
  let p : Prog := { ops, blocks, escapes }
  unless p.wf do throw "the program is not well formed"
  return p

/-- The instructions that the path that carries `c` visits, going back from
the point before the `k`th instruction of `instrs` and remembering `m` there,
each with what it remembers there: down to the top of the block, or to the
first one where it does not go on. -/
def ZerologLintCtx.Prog.visits (p : Prog) (w : WalkFor) (c : Nat) (instrs : List Nat) :
    Nat → Option Nat → List (Nat × Option Nat)
  | 0, _ => []
  | k + 1, m =>
    match instrs[k]? with
    | none => p.visits w c instrs k m
    | some x => (x, m) :: if p.visit w c m x == .on then p.visits w c instrs k (p.setPast m x) else []

/-- What the walks for the terminator `t` met, by name: each way a path ends
or is dropped, on the paths the walks take. The test requires each name on
enough terminators, so that a guard of the walk no program reaches is not
left untested. -/
def ZerologLintCtx.Prog.inPlaceMet (p : Prog) (t : Nat) : List String :=
  match p.termRecv t, p.pointOf t with
  | some r, some (bt, it) =>
    let inChain := p.verdictAt r == .yes
    let calls := p.ctxCalls
    if calls.isEmpty || (inChain && !calls.any fun x => (p.ctxCallOf x).any (·.2)) then []
    else
      let hasCtx := p.hasCtxTable
      let met := (p.sources r).flatMap fun a =>
        let w : WalkFor := ⟨r, a, inChain, hasCtx, p.freshCanRun a bt it⟩
        -- the walk is good only since a fresh `Ctx` call that can run on `a`
        -- cannot run before the point
        let freshAfter := !w.fresh && p.walkGood w bt it && !p.walkGood { w with fresh := true } bt it
        let items := (bt, it, r, none) :: (p.walkSet w bt it).map fun bc => (bc.1, p.blockLen bc.1, bc.2.1, bc.2.2)
        items.flatMap fun (b, k, c, m0) =>
          match p.blocks[b]? with
          | none => []
          | some blk =>
            let ends := (p.visits w c blk.instrs k m0).flatMap fun (x, m) =>
              match p.ctxCallOn w x c m with
              | .set =>
                let rv := (p.ctxCallOf x).map (·.1) |>.getD x
                let byRoot := match p.phiOf c, p.phiOf rv with
                  | some φ, some ψ => p.rootOf φ == p.rootOf ψ
                  | _, _ => false
                -- the call counts only since a nil check rules nil out (#447)
                (if p.mayNil rv && !byRoot then ["set by a nil check"] else []) ++
                  -- the call counts only since its Phi has the root of the
                  -- carried one (#448)
                  (if byRoot && p.phiOf c != p.phiOf rv && !(p.sources rv == [a] && !p.mayNil rv) then
                    ["set by the same root"]
                  else []) ++ ["set"]
              | .fresh =>
                let rv := (p.ctxCallOf x).map (·.1) |>.getD x
                if a ∈ p.sources rv then
                  -- the call is on another Phi that shares the event with
                  -- the carried one: an edge of it (#431), or one that takes
                  -- it as an edge (#438)
                  let other := match p.phiOf c, p.phiOf rv with
                    | some φ, some ψ =>
                      if φ == ψ then []
                      else if (p.evReach φ).contains ψ then ["fresh on an edge of the carried Phi"]
                      else if (p.evReach ψ).contains φ then ["fresh on a Phi with the carried one as an edge"]
                      else []
                    | _, _ => []
                  other ++ ["fresh"]
                else ["fresh on the carried Phi"]
              | .none =>
                if x = a then [if inChain then "origin in a chain with context" else "origin"]
                -- a fresh call that a Ctx call given the context in
                -- scope on the same value after it undoes (#467)
                else if p.ctxCallOn w x c none == .fresh then ["fresh undone by a set on the same value"]
                else []
            let edges := if (p.scanDown w c blk.instrs k m0).1 != .on then [] else
              if blk.preds.isEmpty then ["entry"] else
              (List.range blk.preds.length).flatMap fun j =>
                blk.phis.flatMap fun φ =>
                  if p.phiOf c != some φ then [] else
                  match p.ops[φ]? with
                  | some (.phi edges) =>
                    match edges[j]? with
                    | some e =>
                      if p.isNil e then ["nil edge"]
                      else if p.isOther w e then
                        if hasCtx e then
                          ["edge with context of its own"] ++
                            if freshAfter && a ∈ p.sources e then ["edge with context of its own, fresh call after the point"]
                            else []
                        else ["edge of another event"]
                      else []
                    | none => []
                  | _ => []
            ends ++ edges
      (if inChain then ["fresh call in a chain with context"] else []) ++ met.eraseDups
  | _, _ => []

/-- What a run does at the end of a block that leads to two: the exporter reads
it from the `ssa.If` there, since `Prog` leaves the choice free. -/
inductive Branch where
  /-- The condition `k` that the function is given. -/
  | cond (k : Nat)
  /-- `v == nil`, or `v != nil` when `eq` is false. -/
  | isNil (v : Nat) (eq : Bool)

def branchOf (j : Json) : Except String (Option Branch) := do
  match j.getObjVal? "branch" with
  | .error _ => return none
  | .ok b =>
    match b.getObjValAs? Nat "nil" with
    | .ok v => return some (.isNil v (← b.getObjValAs? Bool "eq"))
    | .error _ => return some (.cond (← b.getObjValAs? Nat "cond"))

/-- Whether a terminator on `r` logs the context of the run, or `none` for a nil
event, which logs nothing. The state of an event (`Ghost.logged`) keeps the
source `stored` past a `Ctx` call given a fresh context, which is the analyzer's
policy (`Entry.results`) and not what zerolog does, so `stored` counts here only
while no such call has run on the event. -/
def ZerologLintCtx.Ghost.logsCtx (g : Ghost) (r : Nat) : Option Bool :=
  match g.org r, g.logged r with
  | some a, .bits s => some (s.event || s.context || (s.stored && g.clean a))
  | _, _ => none

/-- The run of `p` that takes each branch as the conditions `conds` say, from
`s` and `g`, as a run of zerolog with those conditions does: what each
terminator of `terms` that it gets to logs (`Ghost.logsCtx`). Those in
`deferred` log at the end, and `ds` are the ones that wait. Each step is one of
`Prog.step`, and the ghost is `Prog.gstep`'s, so the run is one that
`inPlace_sound` and `deferred_sound` speak of (`GReach`). It fails when no step
of `Prog.step` is the one to take. `fuel` is enough at the number of
instructions and blocks, for a program with no loop. -/
def ZerologLintCtx.Prog.runAs (p : Prog) (branches : List (Option Branch)) (terms deferred : List Nat)
    (conds : List Bool) : Nat → St → Ghost → List Nat → List (Nat × Bool) → Except String (List (Nat × Bool))
  | 0, _, _, _, _ => throw "the run does not end"
  | fuel + 1, s, g, ds, out => do
    let some b := p.blocks[s.blk]? | throw s!"no block {s.blk}"
    let logs := fun (t : Nat) => ((p.termRecv t).bind g.logsCtx).map (t, ·)
    match b.instrs[s.idx]? with
    | some x =>
      let waits := deferred.contains x
      let out := if terms.contains x && !waits then out ++ (logs x).toList else out
      let next := p.step s
      -- The model lets an event of the global Logger hold anything. The
      -- recorder's (testdata/oracle/rec) has no context.
      let real := next.find? fun t => next.length == 1 || lookup t.log x == some (.bits Sources.empty)
      let some t := real | throw s!"no step runs the instruction {x}"
      p.runAs branches terms deferred conds fuel t (p.gstep s t g) (if waits then x :: ds else ds) out
    | none =>
      if b.succs.isEmpty then return out ++ ds.filterMap logs
      let i ← match b.succs, (branches[s.blk]?).join with
        | [_], _ => pure 0
        | _, some (.cond k) =>
          let some c := conds[k]? | throw s!"no condition {k}"
          pure (if c then 0 else 1)
        | _, some (.isNil v eq) =>
          let some w := lookup s.log v | throw s!"a nil check of {v}, which has no value"
          pure (if (w == .nil) == eq then 0 else 1)
        | _, none => throw s!"the branch of block {s.blk} is not read"
      let some t := (p.step s).find? fun t => b.succs[i]? == some t.blk | throw s!"no step takes the branch of block {s.blk}"
      p.runAs branches terms deferred conds fuel t (p.gstep s t g) ds out

def call (j : Json) : Except String Json := do
  let fn ← j.getObjValAs? String "fn"
  match fn with
  | "all" => return toJson (verdictName (Verdict.all (← verdictList j "verdicts")))
  | "some" => return toJson (verdictName (Verdict.some (← verdictList j "verdicts")))
  | "or" =>
    return toJson (verdictName (Verdict.or (← verdictOf (← j.getObjValAs? String "v"))
      (← verdictOf (← j.getObjValAs? String "next"))))
  | "verdictOf" => return toJson (verdictName (Verdict.ofBool (← j.getObjValAs? Bool "found")))
  | "setsCtx" =>
    return toJson ((← stateOf (← j.getObjVal? "st")).setsCtx (← methodOf (← j.getObjVal? "m")))
  | "receiverState" =>
    match (← stateOf (← j.getObjVal? "st")).receiverState (← methodOf (← j.getObjVal? "m")) with
    | none => return Json.mkObj [("ok", false)]
    | some st =>
      return Json.mkObj [("ok", true), ("typ", ztypeName st.typ), ("accepts", toJson st.accepts.toNat)]
  | "traceGraph" =>
    -- the trace of each node of the graph, from nothing in progress
    let g ← (← j.getObjValAs? (List Json) "nodes").mapM nodeOf
    let n := g.length
    unless g.all (fun nd => nd.children.all (· < n)) do throw "an edge leaves the graph"
    return toJson ((List.range n).map fun i => verdictName (trace g n [] i))
  | "program" =>
    -- the trace of the receiver of each terminator
    let p ← progOf j
    let terms ← j.getObjValAs? (List Nat) "terms"
    return toJson (terms.map fun x => verdictName (p.verdictAt x))
  | "inPlace" =>
    -- the analyzer's answer for each terminator, by the id of its call, and
    -- what its walks met, for the floors of the test. A terminator in
    -- `deferred` is answered at the returns after it (`Prog.silentDeferred`),
    -- with its answer at its own point beside it (`atPoint`)
    let p ← progOf j
    let terms ← j.getObjValAs? (List Nat) "terms"
    let deferred := (j.getObjValAs? (List Nat) "deferred").toOption.getD []
    return toJson (terms.map fun t =>
      if deferred.contains t then Json.mkObj
        [("silent", toJson (p.silentDeferred t)), ("atPoint", toJson (p.silentAt t)), ("met", toJson ([] : List String))]
      else Json.mkObj [("silent", toJson (p.silentAt t)), ("met", toJson (p.inPlaceMet t))])
  | "runs" =>
    -- for each terminator, and each value of the three conditions, how many
    -- times the run logs the context, and how many times an event without it.
    -- Bit i of the index is condition i. Null for a program that
    -- `inPlace_sound` does not speak of
    let p ← progOf j
    if !p.wfPlace then return .null
    let terms ← j.getObjValAs? (List Nat) "terms"
    let deferred ← j.getObjValAs? (List Nat) "deferred"
    let branches ← (← j.getObjValAs? (List Json) "blocks").mapM branchOf
    let fuel := (p.blocks.map fun b => b.instrs.length + 1).sum + 1
    let logged ← (List.range 8).mapM fun c =>
      p.runAs branches terms deferred [c % 2 == 1, c / 2 % 2 == 1, c / 4 % 2 == 1] fuel
        (p.initSt [] []) Ghost.init [] []
    return toJson (terms.map fun t => logged.map fun run => [run.count (t, true), run.count (t, false)])
  | "catalog" => return Json.arr (catalog.map entryJson).toArray
  | other => throw s!"unknown fn {other}"

partial def loop (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  let out := match Json.parse line >>= call with
    | .ok v => v.compress
    | .error e => (Json.mkObj [("error", e)]).compress
  stdout.putStrLn out
  stdout.flush
  loop stdin stdout

def main : IO Unit := do
  loop (← IO.getStdin) (← IO.getStdout)
