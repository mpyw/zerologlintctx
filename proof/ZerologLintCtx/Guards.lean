import ZerologLintCtx.Silent

/-!
# The guards are needed

`Tracer.lean` names the choices of the tracer in `Guards`. For each one, this
file gives a program that the tracer without that choice gets wrong, with the
real tracer right on it. A guard with no such program is a guard nobody can
tell from a mistake.

There are two ways to be wrong, and each is a theorem about runs, not about
the verdicts of another definition:

* `Guards.Unsound`: the tracer is silent for a terminator, and some path
  reaches it with an event that has no context. A report is missed.
* `Guards.FalseAlarm`: the tracer reports a terminator, and every path
  reaches it with context. The report is wrong.

The first needs a run, which `Prog.runPicks` follows. The second needs no run
to show the context: the real tracer is silent on the program, and
`silent_sound` says every path has context. It does need a run to say
something: `AllFine` holds of a value that no run gets to, and a report there
is about code that never runs. So each world of a `FalseAlarm` has a theorem
that a run gets to it (`Prog.Defines`), and `proof/guards.sh` fails when one
is missing.

`scripts/controls.sh` seeds the same bug in `internal/chain`, under
`TestProgramAgreesWithLean`, which must catch it. So each guard has a theorem
that says it is needed in the model, and a control that says the Go tests
would notice it missing.

The guards of the memo are `Cycle.lean` (`inProgress_no_wrong`,
`inProgress_yes_wrong`, `keepForever_wrong`).
-/

namespace ZerologLintCtx

open Verdict

/-! ## What wrong means -/

/-- The tracer with the guards `gd` is silent for the terminator on `r`, and
some path reaches it with a value that has no context. -/
def Guards.Unsound (gd : Guards) (p : Prog) (r : Nat) : Prop :=
  p.verdictAtG gd r = yes ∧ ¬ p.AllFine r

/-- The tracer with the guards `gd` reports the terminator on `r`, and every
path reaches it with context. -/
def Guards.FalseAlarm (gd : Guards) (p : Prog) (r : Nat) : Prop :=
  p.verdictAtG gd r ≠ yes ∧ p.AllFine r

/-! ## A run -/

/-- The state after following `picks` from `s`: at each step, the `i`th of the
states that can follow. A branch is two, in the order of `succs`. -/
def Prog.runPicks (p : Prog) : St → List Nat → Option St
  | s, [] => some s
  | s, i :: is => (p.step s)[i]? >>= fun t => p.runPicks t is

theorem Prog.runPicks_reach {p : Prog} :
    ∀ (picks : List Nat) {s t : St}, Reach p s → p.runPicks s picks = some t → Reach p t
  | [], s, t, hs, h => by
    simp only [Prog.runPicks, Option.some.injEq] at h
    subst h
    exact hs
  | i :: is, s, t, hs, h => by
    simp only [Prog.runPicks] at h
    cases hi : (p.step s)[i]? with
    | none => simp [hi] at h
    | some u =>
      simp only [hi] at h
      exact Prog.runPicks_reach is (Reach.step hs (List.mem_of_getElem? hi)) h

/-- The value that the run `picks` gives `r` has no context. -/
def Prog.badRun (p : Prog) (picks : List Nat) (r : Nat) (iv orc : List Nat := []) : Bool :=
  match p.runPicks (p.initSt iv orc) picks with
  | none => false
  | some s =>
    match lookup s.log r with
    | none => false
    | some v => !decide (v.ok Sources.all)

theorem Prog.not_allFine_of_badRun {p : Prog} {picks : List Nat} {r : Nat} {iv orc : List Nat}
    (h : p.badRun picks r iv orc = true) : ¬ p.AllFine r := by
  intro hfine
  unfold Prog.badRun at h
  cases hrun : p.runPicks (p.initSt iv orc) picks with
  | none => simp [hrun] at h
  | some s =>
    cases hl : lookup s.log r with
    | none => simp [hrun, hl] at h
    | some v =>
      simp only [hrun, hl, Bool.not_eq_true', decide_eq_false_iff_not] at h
      exact h (hfine s (Prog.runPicks_reach picks (Reach.init iv orc) hrun) v hl)

/-- A guard is needed when, without it, the tracer is silent for a
terminator that a run reaches with no context. The tracer with it is not. The
run is given the values of its `once` indexes (`iv`) and its `many` indexes
(`orc`). -/
theorem Guards.unsound_of_badRunWith {gd : Guards} {p : Prog} {r : Nat} (iv orc picks : List Nat)
    (hwf : p.wf = true) (hg : p.verdictAtG gd r = yes) (hbad : p.badRun picks r iv orc = true) :
    gd.Unsound p r ∧ p.verdictAt r ≠ yes :=
  ⟨⟨hg, Prog.not_allFine_of_badRun hbad⟩,
    fun h => Prog.not_allFine_of_badRun hbad (silent_sound p hwf h)⟩

/-- `Guards.unsound_of_badRunWith`, for a program with no indexes. -/
theorem Guards.unsound_of_badRun {gd : Guards} {p : Prog} {r : Nat} (picks : List Nat)
    (hwf : p.wf = true) (hg : p.verdictAtG gd r = yes) (hbad : p.badRun picks r = true) :
    gd.Unsound p r ∧ p.verdictAt r ≠ yes :=
  Guards.unsound_of_badRunWith [] [] picks hwf hg hbad

/-- Some run of `p` gives `r` a value. A `FalseAlarm` on `r` is about code that
runs only with this. -/
def Prog.Defines (p : Prog) (r : Nat) : Prop :=
  ∃ s, Reach p s ∧ (lookup s.log r).isSome

/-- The run `picks` gives `r` a value. -/
def Prog.defRun (p : Prog) (picks : List Nat) (r : Nat) (iv orc : List Nat := []) : Bool :=
  match p.runPicks (p.initSt iv orc) picks with
  | none => false
  | some s => (lookup s.log r).isSome

theorem Prog.defines_of_defRun {p : Prog} {picks : List Nat} {r : Nat} {iv orc : List Nat}
    (h : p.defRun picks r iv orc = true) : p.Defines r := by
  unfold Prog.defRun at h
  cases hrun : p.runPicks (p.initSt iv orc) picks with
  | none => simp [hrun] at h
  | some s =>
    simp only [hrun] at h
    exact ⟨s, Prog.runPicks_reach picks (Reach.init iv orc) hrun, h⟩

/-- A guard is needed when, without it, the tracer reports a terminator that
has context on every path. The tracer with it is silent, which `silent_sound`
turns into the context on every path. -/
theorem Guards.falseAlarm_of_silent {gd : Guards} {p : Prog} {r : Nat}
    (hwf : p.wf = true) (hg : p.verdictAtG gd r ≠ yes) (hy : p.verdictAt r = yes) :
    gd.FalseAlarm p r ∧ p.verdictAt r = yes :=
  ⟨⟨hg, silent_sound p hwf hy⟩, hy⟩

/-! ## Naming the calls -/

/-- The place of a function or method of zerolog in the catalog. -/
def ix (recv : ZType) (name : String) : Nat :=
  catalog.findIdx fun e => e.pkg == .zerolog && e.recv == recv && e.name == name

/-- `zerolog.New(w)`: a Logger with no context. -/
def opNew : Op := .call (ix .none "New") none false

/-- A call of the method `name` of `recv`, on the value `r`. -/
def opOn (recv : ZType) (name : String) (r : Nat) (fresh : Bool := false) : Op :=
  .call (ix recv name) (some r) fresh

/-- A block that runs the instructions `is` and then leads to `succs`. -/
def blk (preds : List Nat) (phis is succs : List Nat) (clo : Bool := false) : Block :=
  { preds, phis, instrs := is, succs, clo }

/-- Entry, two ways, and a join with the Phi `x`:

```
b0 → b1 → b3
b0 → b2 → b3
```
-/
def diamond (ops : List Op) (entry : List Nat) (x : Nat) : Prog where
  ops := ops
  blocks := [blk [] [] entry [1, 2], blk [0] [] [] [3], blk [0] [] [] [3], blk [1, 2] [x] [] []]

/-! ## A nil event on a Phi is neutral -/

/-- ```go
var e *zerolog.Event                // 0
if c {
    e = zerolog.New(w).Info().Ctx(ctx)    // 1, 2, 3
}
e.Msg("x")                          // the Phi, 4
```
Every path gives a nil event, which logs nothing, or an event with context. -/
def nilWorld : Prog :=
  diamond [.nilConst, opNew, opOn .logger "Info" 1, opOn .event "Ctx" 2, .phi [0, 3]] [0, 1, 2, 3] 4

theorem nilNeutral_needed :
    ({ Guards.real with nilNeutral := false }).FalseAlarm nilWorld 4 ∧ nilWorld.verdictAt 4 = yes :=
  Guards.falseAlarm_of_silent (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- A run gets to the terminator of `nilNeutral_needed`. -/
theorem nilWorld_defines : nilWorld.Defines 4 :=
  Prog.defines_of_defRun (iv := []) (orc := []) (picks := [0, 0, 0, 0, 0, 0]) (by decide +kernel)

/-- ```go
zerolog.New(w).Info().Ctx(ctx).Discard() // 0, 1, 2, 3
```
`Discard` returns nil, which logs nothing. -/
def discardWorld : Prog where
  ops := [opNew, opOn .logger "Info" 0, opOn .event "Ctx" 1, opOn .event "Discard" 2]
  blocks := [blk [] [] [0, 1, 2, 3] []]

/-- A nil event that a method is called on, or that is logged, is `yes`, as
one on a Phi is `neutral`: it logs nothing, and `neutral` there would be
reported, as a value with no source is. -/
theorem nilDirect_needed :
    ({ Guards.real with nilNeutral := false }).FalseAlarm discardWorld 3 ∧
      discardWorld.verdictAt 3 = yes :=
  Guards.falseAlarm_of_silent (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- A run gets to the terminator of `nilDirect_needed`. -/
theorem discardWorld_defines : discardWorld.Defines 3 :=
  Prog.defines_of_defRun (iv := []) (orc := []) (picks := [0, 0, 0, 0]) (by decide +kernel)

/-! ## A Phi has context when every edge has -/

/-- ```go
l := zerolog.New(w)
var e *zerolog.Event
if c { e = l.Info().Ctx(ctx) } else { e = l.Info() }
e.Msg("x")
```
-/
def phiWorld : Prog :=
  diamond [opNew, opOn .logger "Info" 0, opOn .event "Ctx" 1, opOn .logger "Info" 0, .phi [2, 3]]
    [0, 1, 2, 3] 4

theorem phiAll_needed :
    ({ Guards.real with phiAll := false }).Unsound phiWorld 4 ∧ phiWorld.verdictAt 4 ≠ yes :=
  Guards.unsound_of_badRun [0, 0, 0, 0, 1, 0] (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-! ## A fresh context is no context -/

/-- ```go
zerolog.New(w).Info().Ctx(context.Background()).Msg("x")
```
-/
def freshWorld : Prog where
  ops := [opNew, opOn .logger "Info" 0, opOn .event "Ctx" 1 true]
  blocks := [blk [] [] [0, 1, 2] []]

theorem freshNoCtx_needed :
    ({ Guards.real with freshNoCtx := false }).Unsound freshWorld 2 ∧ freshWorld.verdictAt 2 ≠ yes :=
  Guards.unsound_of_badRun [0, 0, 0] (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ## Logger.Output drops the context, and only a stored Logger counts past it -/

/-- ```go
l := zerolog.New(w).With().Ctx(ctx).Logger()
l.Output(w).Info().Msg("x")
```
`Logger.Output` is a new Logger, with no `ctx` (`log.go:263`). -/
def outputWorld : Prog where
  ops := [opNew, opOn .logger "With" 0, opOn .context "Ctx" 1, opOn .context "Logger" 2,
          opOn .logger "Output" 3, opOn .logger "Info" 4]
  blocks := [blk [] [] [0, 1, 2, 3, 4, 5] []]

/-- `receiverState`, with a chain method that keeps every source: `Logger.Output`
no longer drops the sources that are not stored. -/
def TraceState.receiverStateKeepsAll (st : TraceState) (m : Method) : Option TraceState :=
  st.receiverState { m with keeps := Sources.all }

/-- `setsCtx`, with a source that counts for any state: a state that accepts
`stored` only still takes `Context.Ctx` for a source. -/
def TraceState.setsCtxAny (st : TraceState) (m : Method) : Bool :=
  st.setsCtx { m with source := Sources.all }

theorem narrow_needed :
    ({ Guards.real with receiverState := TraceState.receiverStateKeepsAll }).Unsound outputWorld 5 ∧
      outputWorld.verdictAt 5 ≠ yes :=
  Guards.unsound_of_badRun [0, 0, 0, 0, 0, 0] (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem accepts_needed :
    ({ Guards.real with setsCtx := TraceState.setsCtxAny }).Unsound outputWorld 5 ∧
      outputWorld.verdictAt 5 ≠ yes :=
  Guards.unsound_of_badRun [0, 0, 0, 0, 0, 0] (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-! ## A func literal that returns its parameter

```go
id := func(e *zerolog.Event) *zerolog.Event { return e }
l := zerolog.New(w)
a := id(l.Info().Ctx(ctx))   // 5
b := id(l.Info())            // 6
```
-/

def idWorld : Prog where
  ops := [opNew, opOn .logger "Info" 0, opOn .event "Ctx" 1, opOn .logger "Info" 0,
          .litParam [2, 3], .litCall 4 2, .litCall 4 3]
  blocks := [blk [] [] [0, 1, 2, 3, 5, 6] []]

/-- The call is what that call passes, and not what every call of the literal
passes: `a` has context, though `b` has none. -/
theorem litArg_needed :
    ({ Guards.real with litArg := false }).FalseAlarm idWorld 5 ∧ idWorld.verdictAt 5 = yes :=
  Guards.falseAlarm_of_silent (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- A run gets to the terminator of `litArg_needed`. -/
theorem idWorld_defines : idWorld.Defines 5 :=
  Prog.defines_of_defRun (iv := []) (orc := []) (picks := [0, 0, 0, 0, 0]) (by decide +kernel)

/-- The parameter has context when every call passes an argument that has:
the call of `b` passes none, and a terminator on the parameter in the body
sees it. The exporter does not give the body of a func literal, so the Go
side of this guard is held to the fixtures (`scripts/controls.sh`). -/
theorem argsAll_needed :
    ({ Guards.real with argsAll := false }).Unsound idWorld 4 ∧ idWorld.verdictAt 4 ≠ yes :=
  Guards.unsound_of_badRun [0, 0, 0, 0, 0, 0] (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-! ## Stores and loads

A struct, an array or a slice that holds events is a variable that is made
(`root true`, `ssa.Alloc` or `ssa.MakeSlice`), or what a pointer parameter
points to (`root false`). The addresses of its fields and elements are
`fieldAddr` and `indexAddr`. A read of one is a load, and the tracer finds what
it sees by walking back from it (`Prog.table`). Each world below names one
choice of that walk. -/

def holderA : Nat := 0

def holderB : Nat := 1

/-- ```go
var h holder
l := zerolog.New(w)
h.a = l.Info()
h.a = l.Info().Ctx(ctx)
h.a.Msg("x")
```
The second store writes the field on every run, so the read sees that one only. -/
def mustWorld : Prog where
  ops := [.root true, .fieldAddr 0 holderA, opNew, opOn .logger "Info" 2, .store 1 3,
          opOn .logger "Info" 2, opOn .event "Ctx" 5, .store 1 6, .load 1]
  blocks := [blk [] [] [0, 2, 3, 4, 5, 6, 7, 8] []]

/-- A store that writes the field on every run ends the walk. -/
theorem mustStop_needed :
    ({ Guards.real with coverOf := fun (c : Cover) => if c = Cover.must then Cover.may else c }).FalseAlarm mustWorld 8 ∧
      mustWorld.verdictAt 8 = yes :=
  Guards.falseAlarm_of_silent (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- A run gets to the terminator of `mustStop_needed`. -/
theorem mustWorld_defines : mustWorld.Defines 8 :=
  Prog.defines_of_defRun (iv := []) (orc := []) (picks := [0, 0, 0, 0, 0, 0, 0, 0]) (by decide +kernel)

/-- ```go
var arr [2]*zerolog.Event
l := zerolog.New(w)
arr[0] = l.Info()
arr[n] = l.Info().Ctx(ctx)
arr[0].Msg("x")
```
`n` is 1: the second store is to another element. -/
def mayWorld : Prog where
  ops := [.root true, .indexAddr 0 (.const 0), .indexAddr 0 (.once 0), opNew, opOn .logger "Info" 3,
          .store 1 4, opOn .logger "Info" 3, opOn .event "Ctx" 6, .store 2 7, .load 1]
  blocks := [blk [] [] [0, 3, 4, 5, 6, 7, 8, 9] []]

/-- A store that may write the element does not end the walk. -/
theorem mayContinues_needed :
    ({ Guards.real with coverOf := fun (c : Cover) => if c = Cover.may then Cover.must else c }).Unsound mayWorld 9 ∧
      mayWorld.verdictAt 9 ≠ yes :=
  Guards.unsound_of_badRunWith [1] [] [0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- ```go
var h holder
l := zerolog.New(w)
h.a = l.Info().Ctx(ctx)
h.b = l.Info()
h.a.Msg("x")
```
-/
def disjointWorld : Prog where
  ops := [.root true, .fieldAddr 0 holderA, .fieldAddr 0 holderB, opNew, opOn .logger "Info" 3,
          opOn .event "Ctx" 4, .store 1 5, opOn .logger "Info" 3, .store 2 7, .load 1]
  blocks := [blk [] [] [0, 3, 4, 5, 6, 7, 8, 9] []]

/-- A store to another field is not one of the values the read sees. -/
theorem disjoint_needed :
    ({ Guards.real with coverOf := fun (c : Cover) => if c = Cover.none then Cover.may else c }).FalseAlarm disjointWorld 9 ∧
      disjointWorld.verdictAt 9 = yes :=
  Guards.falseAlarm_of_silent (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- A run gets to the terminator of `disjoint_needed`. -/
theorem disjointWorld_defines : disjointWorld.Defines 9 :=
  Prog.defines_of_defRun (iv := []) (orc := []) (picks := [0, 0, 0, 0, 0, 0, 0, 0]) (by decide +kernel)

/-- ```go
for c {
    var k holder
    if c2 { k.a = l.Info().Ctx(ctx) }
    k.a.Msg("x")
    k.a = l.Info()
}
```
The store at the end of the loop is to the `k` of the run before. -/
def allocWorld : Prog where
  ops := [.root true, .fieldAddr 0 holderA, opNew, opOn .logger "Info" 2, opOn .logger "Info" 2,
          opOn .event "Ctx" 4, .store 1 5, .load 1, .store 1 3]
  blocks := [blk [] [] [2, 3, 4, 5] [1], blk [0, 3] [] [0] [2, 3], blk [1] [] [6] [3],
             blk [1, 2] [] [7, 8] [1]]

/-- The walk ends at the declaration of the variable, so a loop that makes it
again does not read what the run before left. -/
theorem allocStops_needed :
    ({ Guards.real with allocStops := false }).FalseAlarm allocWorld 7 ∧
      allocWorld.verdictAt 7 = yes :=
  Guards.falseAlarm_of_silent (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- A run gets to the terminator of `allocStops_needed`. -/
theorem allocWorld_defines : allocWorld.Defines 7 :=
  Prog.defines_of_defRun (iv := []) (orc := []) (picks := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (by decide +kernel)

/-- ```go
var h holder
if c { h.a = l.Info().Ctx(ctx) }
h.a.Msg("x")
```
-/
def zeroWorld : Prog where
  ops := [.root true, .fieldAddr 0 holderA, opNew, opOn .logger "Info" 2, opOn .event "Ctx" 3,
          .store 1 4, .load 1]
  blocks := [blk [] [] [0, 2] [1, 2], blk [0] [] [3, 4, 5] [3], blk [0] [] [] [3],
             blk [1, 2] [] [6] []]

/-- What a variable holds before anything is stored is a nil event, which is
neutral. -/
theorem zeroNeutral_needed :
    ({ Guards.real with zeroNeutral := false }).FalseAlarm zeroWorld 6 ∧
      zeroWorld.verdictAt 6 = yes :=
  Guards.falseAlarm_of_silent (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- A run gets to the terminator of `zeroNeutral_needed`. -/
theorem zeroWorld_defines : zeroWorld.Defines 6 :=
  Prog.defines_of_defRun (iv := []) (orc := []) (picks := [0, 0, 0, 0, 0, 0, 0, 0]) (by decide +kernel)

/-- ```go
func f(q *holder) {
    if c { q.a = l.Info().Ctx(ctx) }
    q.a.Msg("x")
}
```
-/
def entryWorld : Prog where
  ops := [.root false, .fieldAddr 0 holderA, opNew, opOn .logger "Info" 2, opOn .event "Ctx" 3,
          .store 1 4, .load 1]
  blocks := [blk [] [] [2] [1, 2], blk [0] [] [3, 4, 5] [3], blk [0] [] [] [3],
             blk [1, 2] [] [6] []]

/-- A path that gets to the entry of the function reads what the caller left in
the pointer's target, which nothing is known of. -/
theorem entryUnknown_needed :
    ({ Guards.real with entryUnknown := false }).Unsound entryWorld 6 ∧
      entryWorld.verdictAt 6 ≠ yes :=
  Guards.unsound_of_badRun [0, 1, 0, 1] (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- ```go
var h holder
if c { h.a = l.Info().Ctx(ctx) } else { h.a = l.Info() }
h.a.Msg("x")
```
-/
def storesWorld : Prog where
  ops := [.root true, .fieldAddr 0 holderA, opNew, opOn .logger "Info" 2, opOn .event "Ctx" 3,
          .store 1 4, opOn .logger "Info" 2, .store 1 6, .load 1]
  blocks := [blk [] [] [0, 2] [1, 2], blk [0] [] [3, 4, 5] [3], blk [0] [] [6, 7] [3],
             blk [1, 2] [] [8] []]

/-- A read that sees two stores has context when each of them gives it. -/
theorem storesAll_needed :
    ({ Guards.real with storesAll := false }).Unsound storesWorld 8 ∧
      storesWorld.verdictAt 8 ≠ yes :=
  Guards.unsound_of_badRun [0, 0, 1, 0, 0, 0, 0] (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- ```go
var h holder
if c { h.a = nil } else { h.a = l.Info().Ctx(ctx) }
h.a.Msg("x")
```
-/
def nilStoreWorld : Prog where
  ops := [.root true, .fieldAddr 0 holderA, .nilConst, opNew, opOn .logger "Info" 3,
          opOn .event "Ctx" 4, .store 1 2, .store 1 5, .load 1]
  blocks := [blk [] [] [0, 2, 3] [1, 2], blk [0] [] [6] [3], blk [0] [] [4, 5, 7] [3],
             blk [1, 2] [] [8] []]

/-- A nil event that is stored is neutral, as one on a Phi is. -/
theorem nilStore_needed :
    ({ Guards.real with nilNeutral := false }).FalseAlarm nilStoreWorld 8 ∧
      nilStoreWorld.verdictAt 8 = yes :=
  Guards.falseAlarm_of_silent (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- A run gets to the terminator of `nilStore_needed`. -/
theorem nilStoreWorld_defines : nilStoreWorld.Defines 8 :=
  Prog.defines_of_defRun (iv := []) (orc := []) (picks := [0, 0, 0, 0, 0, 0, 0]) (by decide +kernel)

/-- ```go
var arr [2]*zerolog.Event
arr[1] = l.Info()
arr[n] = l.Info().Ctx(ctx)
arr[n].Msg("x")
```
-/
def onceWorld : Prog where
  ops := [.root true, .indexAddr 0 (.const 1), .indexAddr 0 (.once 0), opNew, opOn .logger "Info" 3,
          .store 1 4, opOn .logger "Info" 3, opOn .event "Ctx" 6, .store 2 7,
          .indexAddr 0 (.once 0), .load 9]
  blocks := [blk [] [] [0, 3, 4, 5, 6, 7, 8, 10] []]

/-- An index that is a parameter is one value wherever it is met, so a store
at it writes the element that a read at it sees. -/
theorem onceSame_needed :
    ({ Guards.real with ixCover := fun a b =>
        match a, b with
        | .once _, .once _ => .may
        | _, _ => Ix.cover a b }).FalseAlarm onceWorld 10 ∧ onceWorld.verdictAt 10 = yes :=
  Guards.falseAlarm_of_silent (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- A run gets to the terminator of `onceSame_needed`. -/
theorem onceWorld_defines : onceWorld.Defines 10 :=
  Prog.defines_of_defRun (iv := []) (orc := []) (picks := [0, 0, 0, 0, 0, 0, 0, 0]) (by decide +kernel)

/-- ```go
var arr [2]*zerolog.Event
arr[0] = l.Info()
arr[i] = l.Info().Ctx(ctx)
arr[j].Msg("x")
```
-/
def manyWorld : Prog where
  ops := [.root true, .indexAddr 0 (.const 0), .indexAddr 0 .many, opNew, opOn .logger "Info" 3,
          .store 1 4, opOn .logger "Info" 3, opOn .event "Ctx" 6, .store 2 7,
          .indexAddr 0 .many, .load 9]
  blocks := [blk [] [] [0, 3, 4, 5, 6, 7, 8, 10] []]

/-- An index that is computed on each run, such as one of a loop, is not one
value, so a store at it may write another element than a read at it sees. -/
theorem manyNotOnce_needed :
    ({ Guards.real with ixCover := fun a b =>
        match a, b with
        | .many, .many => .must
        | _, _ => Ix.cover a b }).Unsound manyWorld 10 ∧ manyWorld.verdictAt 10 ≠ yes :=
  Guards.unsound_of_badRunWith [] [1, 0] [0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-! ## Closures that capture

A variable that a closure captures is a root of the function that makes it,
which the body reads by the same id (go/ssa gives the closure its address as a
`FreeVar`). The body is blocks of its own, with `clo` set, and the function
runs it with `callFn` where `closureRunsOf` finds the closure called
(`closure.go:583`). A read in the body that no store of the body reaches is a
read of the variable as it is when the closure runs, so the walk goes on from
each call (`walkToRuns`, `store.go:1932`). Each world below names one choice of
that. -/

/-- ```go
var e *zerolog.Event
e = l.Info().Ctx(ctx)
g := func() { e.Msg("x") }
g()
```
-/
def capWorld : Prog where
  ops := [.root true, opNew, opOn .logger "Info" 1, opOn .event "Ctx" 2, .store 0 3, .mkClosure 1,
          .callFn 1, .load 0]
  blocks := [blk [] [] [0, 1, 2, 3, 4, 5, 6] [], blk [] [] [7] [] true]

/-- The tracer is silent on the terminator in the body, and `silent_sound` says
that each run gives it an event with context. -/
theorem capWorld_fine : capWorld.verdictAt 7 = yes ∧ capWorld.AllFine 7 :=
  have h : capWorld.verdictAt 7 = yes := by decide +kernel
  ⟨h, silent_sound capWorld (by decide +kernel) h⟩

/-- A variable that a closure captures holds what reaches the calls of the
closure. Where it is not known, the read is a `no`. -/
theorem capturedKnown_needed :
    ({ Guards.real with capturedKnown := false }).FalseAlarm capWorld 7 ∧
      capWorld.verdictAt 7 = yes :=
  Guards.falseAlarm_of_silent (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- A run gets to the terminator of `capturedKnown_needed`. -/
theorem capWorld_defines : capWorld.Defines 7 :=
  Prog.defines_of_defRun (iv := []) (orc := []) (picks := [0, 0, 0, 0, 0, 0, 0, 0]) (by decide +kernel)

/-- ```go
var e *zerolog.Event
e = l.Info().Ctx(ctx)
g := func() { e.Msg("x") }
e = l.Info()
g()
```
The closure reads `e` when it runs, which is after the second store. -/
def runWorld : Prog where
  ops := [.root true, opNew, opOn .logger "Info" 1, opOn .event "Ctx" 2, .store 0 3, .mkClosure 1,
          opOn .logger "Info" 1, .store 0 6, .callFn 1, .load 0]
  blocks := [blk [] [] [0, 1, 2, 3, 4, 5, 6, 7, 8] [], blk [] [] [9] [] true]

/-- A closure that is only called reads what reaches the call, not what reaches
where it was made. -/
theorem atCalls_needed :
    ({ Guards.real with atCalls := false }).Unsound runWorld 9 ∧ runWorld.verdictAt 9 ≠ yes :=
  Guards.unsound_of_badRun [0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- ```go
var e *zerolog.Event
e = l.Info()
g := func() { e.Msg("x") }
g()
e = l.Info().Ctx(ctx)
g()
```
-/
def twiceWorld : Prog where
  ops := [.root true, opNew, opOn .logger "Info" 1, .store 0 2, .mkClosure 1, .callFn 1,
          opOn .logger "Info" 1, opOn .event "Ctx" 6, .store 0 7, .callFn 1, .load 0]
  blocks := [blk [] [] [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [], blk [] [] [10] [] true]

/-- The closure reads what reaches each of its calls. The first sees an event
that has no context. -/
theorem allCalls_needed :
    ({ Guards.real with allCalls := false }).Unsound twiceWorld 10 ∧ twiceWorld.verdictAt 10 ≠ yes :=
  Guards.unsound_of_badRun [0, 0, 0, 0, 0, 0, 0] (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- ```go
var e *zerolog.Event
e = l.Info().Ctx(ctx)
g := func() {
	h := func() { e.Msg("x") }
	h()
}
g()
```
`h` is nested in `g`, and `e` is the variable that `g` captures. -/
def nestWorld : Prog where
  ops := [.root true, opNew, opOn .logger "Info" 1, opOn .event "Ctx" 2, .store 0 3, .mkClosure 1,
          .callFn 1, .mkClosure 2, .callFn 2, .load 0]
  blocks := [blk [] [] [0, 1, 2, 3, 4, 5, 6] [], blk [] [] [7, 8] [] true, blk [] [] [9] [] true]

/-- A walk for a nested closure that gets back from its call to the entry of the
body that called it goes on from where that body runs. Taken for the entry of
the function there, the read is a `no`. -/
theorem nestedRuns_needed :
    ({ Guards.real with nestedRuns := false }).FalseAlarm nestWorld 9 ∧ nestWorld.verdictAt 9 = yes :=
  Guards.falseAlarm_of_silent (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- A run gets to the terminator of `nestedRuns_needed`. -/
theorem nestWorld_defines : nestWorld.Defines 9 :=
  Prog.defines_of_defRun (iv := []) (orc := []) (picks := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (by decide +kernel)

/-- ```go
var e *zerolog.Event
e = l.Info().Ctx(ctx)
g := func() {
	h := func() { e.Msg("x") }
	defer h()
}
g()
e = l.Info()
```
`h` is nested in `g`, and deferred there: it runs when the body of `g` returns,
before the store after the call. -/
def nestDeferWorld : Prog where
  ops := [.root true, opNew, opOn .logger "Info" 1, opOn .event "Ctx" 2, .store 0 3, .mkClosure 1,
          .callFn 1, .mkClosure 2, .deferFn 2, .load 0, opOn .logger "Info" 1, .store 0 10]
  blocks := [blk [] [] [0, 1, 2, 3, 4, 5, 6, 10, 11] [], blk [] [] [7, 8] [] true, blk [] [] [9] [] true]

/-- The tracer is silent on the terminator in the nested body, and `silent_sound`
says that each run gives it an event with context: the program is well formed,
and the nested body runs at the return of `g`. -/
theorem nestDeferWorld_fine : nestDeferWorld.verdictAt 9 = yes ∧ nestDeferWorld.AllFine 9 :=
  have h : nestDeferWorld.verdictAt 9 = yes := by decide +kernel
  ⟨h, silent_sound nestDeferWorld (by decide +kernel) h⟩

/-- The walk back from the return of `g` after the `defer` gets to the entry of
`g`, and goes on from where `g` runs. Taken for the entry of the function there,
the read is a `no`. -/
theorem nestedRuns_deferred_needed :
    ({ Guards.real with nestedRuns := false }).FalseAlarm nestDeferWorld 9 ∧ nestDeferWorld.verdictAt 9 = yes :=
  Guards.falseAlarm_of_silent (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- A run gets to the terminator of `nestedRuns_deferred_needed`. -/
theorem nestDeferWorld_defines : nestDeferWorld.Defines 9 :=
  Prog.defines_of_defRun (iv := []) (orc := []) (picks := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (by decide +kernel)

/-- ```go
var e *zerolog.Event
e = l.Info().Ctx(ctx)
g := func() {
	go func() { e.Msg("x") }()
}
g()
e = l.Info()
```
The goroutine is nested in `g`, and escapes: it may run after `g` returns
(#473). -/
def nestEscWorld : Prog where
  ops := [.root true, opNew, opOn .logger "Info" 1, opOn .event "Ctx" 2, .store 0 3, .mkClosure 1,
          .callFn 1, .mkClosure 2, .load 0, opOn .logger "Info" 1, .store 0 9]
  blocks := [blk [] [] [0, 1, 2, 3, 4, 5, 6, 9, 10] [], blk [] [] [7] [] true, blk [] [] [8] [] true]
  escapes := [2]

/-- A walk for a nested closure that escapes goes on from each call of the body
that made it, with the stores after the call too. The goroutine may run after
`e = l.Info()`, and the run that starts it there logs with no context. Without
the guard, the tracer reads `e` as a read in `g` does, from the call only, and
is silent. -/
theorem lateRuns_needed :
    ({ Guards.real with lateRuns := false }).Unsound nestEscWorld 8 ∧ nestEscWorld.verdictAt 8 ≠ yes :=
  Guards.unsound_of_badRun [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- ```go
var e *zerolog.Event
e = l.Info()
g := func() {
	go func() { e.Msg("x") }()
}
e = l.Info().Ctx(ctx)
g()
```
The last store is before the call of `g`. -/
def nestEscFineWorld : Prog where
  ops := [.root true, opNew, opOn .logger "Info" 1, .store 0 2, .mkClosure 1, opOn .logger "Info" 1,
          opOn .event "Ctx" 5, .store 0 6, .callFn 1, .mkClosure 2, .load 0]
  blocks := [blk [] [] [0, 1, 2, 3, 4, 5, 6, 7, 8] [], blk [] [] [9] [] true, blk [] [] [10] [] true]
  escapes := [2]

/-- The tracer is silent on the terminator in the goroutine, and `silent_sound`
says that each run gives it an event with context: the program is well formed,
and the goroutine runs at any point of the function after the call of `g`. -/
theorem nestEscFineWorld_fine : nestEscFineWorld.verdictAt 10 = yes ∧ nestEscFineWorld.AllFine 10 :=
  have h : nestEscFineWorld.verdictAt 10 = yes := by decide +kernel
  ⟨h, silent_sound nestEscFineWorld (by decide +kernel) h⟩

/-! ## Closures that are deferred

A closure that is only deferred runs at each return after the `defer`
(`Prog.step`): the body of the latest runs first, and comes back to the return.
A read in the body that no store of the body reaches goes on from the end of
each block after the `defer` that returns, back along the paths that pass the
`defer` (`walkToRuns`, `store.go:1928`, and `walkDeferred`, `store.go:1980`). -/

/-- ```go
var e *zerolog.Event
e = l.Info()
g := func() { e.Msg("x") }
defer g()
e.Object("k", obj)      // obj.MarshalZerologObject may panic
e = l.Info().Ctx(ctx)
```
-/
def deferWorld : Prog where
  ops := [.root true, opNew, opOn .logger "Info" 1, .store 0 2, .mkClosure 1, .deferFn 1,
          opOn .event "Object" 2, opOn .logger "Info" 1, opOn .event "Ctx" 7, .store 0 8, .load 0]
  blocks := [blk [] [] [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [], blk [] [] [10] [] true]

/-- The tracer is silent on the terminator in the body, and `silent_sound` says
that each run gives it an event with context: in the model, the body runs at
the return. -/
theorem deferWorld_fine : deferWorld.verdictAt 10 = yes ∧ deferWorld.AllFine 10 :=
  have h : deferWorld.verdictAt 10 = yes := by decide +kernel
  ⟨h, silent_sound deferWorld (by decide +kernel) h⟩

/-- The run that `picks` takes has deferred a closure, and the last store to
`l` left a value with no context: a panic there would run the body, which reads
`l`. -/
def Prog.panicRun (p : Prog) (picks : List Nat) (l : Loc) : Bool :=
  match p.runPicks (p.initSt [] []) picks with
  | none => false
  | some s =>
    !s.defers.isEmpty &&
      match lastWrite s.mem l with
      | some c => !decide (c.val.ok Sources.all)
      | none => false

theorem Prog.panicRun_spec {p : Prog} {picks : List Nat} {l : Loc} (h : p.panicRun picks l = true) :
    ∃ s, Reach p s ∧ s.defers ≠ [] ∧ ∃ c, lastWrite s.mem l = some c ∧ ¬ c.val.ok Sources.all := by
  unfold Prog.panicRun at h
  cases hrun : p.runPicks (p.initSt [] []) picks with
  | none => simp [hrun] at h
  | some s =>
    simp only [hrun, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
    refine ⟨s, Prog.runPicks_reach picks (Reach.init [] []) hrun, h.1, ?_⟩
    have h2 := h.2
    cases hl : lastWrite s.mem l with
    | none => simp [hl] at h2
    | some c =>
      simp only [hl, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at h2
      exact ⟨c, rfl, h2⟩

/-- **What it costs that a deferred closure runs at the return.** A panic runs
the deferred calls where it happens, which the model does not have: a run in
it returns from each call it makes. In `deferWorld`, the tracer is silent, and a
run that has deferred the closure gets to `e.Object` with `e` holding an event
that has no context. If the marshaler panics there, the body logs it. This is
the known limitation "Panics", for a closure
(`limitationDeferredClosurePanicInCall` in `testdata/src/zerolog/deferred`). -/
theorem deferredClosure_returns_needed :
    deferWorld.verdictAt 10 = yes ∧ deferWorld.pointOf 6 = some (0, 6) ∧
      ∃ s, Reach deferWorld s ∧ s.blk = 0 ∧ s.idx = 6 ∧ s.defers ≠ [] ∧
        ∃ c, lastWrite s.mem ⟨0, 1, []⟩ = some c ∧ ¬ c.val.ok Sources.all := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  have h : deferWorld.panicRun [0, 0, 0, 0, 0, 0] ⟨0, 1, []⟩ = true := by decide +kernel
  have hpos : (deferWorld.runPicks (deferWorld.initSt [] []) [0, 0, 0, 0, 0, 0]).map (fun s => (s.blk, s.idx)) =
      some (0, 6) := by decide +kernel
  unfold Prog.panicRun at h
  cases hrun : deferWorld.runPicks (deferWorld.initSt [] []) [0, 0, 0, 0, 0, 0] with
  | none => simp [hrun] at h
  | some s =>
    rw [hrun] at hpos
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hpos
    simp only [hrun, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
    refine ⟨s, Prog.runPicks_reach _ (Reach.init [] []) hrun, hpos.1, hpos.2, h.1, ?_⟩
    have h2 := h.2
    cases hl : lastWrite s.mem ⟨0, 1, []⟩ with
    | none => simp [hl] at h2
    | some c =>
      simp only [hl, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at h2
      exact ⟨c, rfl, h2⟩

/-- A closure that is only deferred reads what reaches the returns after the
`defer`, not what reaches the `defer`. -/
theorem deferAtReturns_needed :
    ({ Guards.real with deferAtReturns := false }).FalseAlarm deferWorld 10 ∧
      deferWorld.verdictAt 10 = yes :=
  Guards.falseAlarm_of_silent (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- A run gets to the terminator of `deferAtReturns_needed`. -/
theorem deferWorld_defines : deferWorld.Defines 10 :=
  Prog.defines_of_defRun (iv := []) (orc := []) (picks := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (by decide +kernel)

/-- ```go
var e *zerolog.Event
e = l.Info()
g := func() { e.Msg("x") }
if c {
    defer g()
    e = l.Info().Ctx(ctx)
}
return                  // a path that skips the if defers nothing
```
-/
def throughWorld : Prog where
  ops := [.root true, opNew, opOn .logger "Info" 1, .store 0 2, .mkClosure 3, .deferFn 3,
          opOn .logger "Info" 1, opOn .event "Ctx" 6, .store 0 7, .load 0]
  blocks := [blk [] [] [0, 1, 2, 3, 4] [1, 2], blk [0] [] [5, 6, 7, 8] [2], blk [0, 1] [] [] [],
             blk [] [] [9] [] true]

/-- The walk back from a return keeps to the paths that pass the `defer`: on the
path that skips it, the closure does not run. -/
theorem deferThrough_needed :
    ({ Guards.real with deferThrough := false }).FalseAlarm throughWorld 9 ∧
      throughWorld.verdictAt 9 = yes :=
  Guards.falseAlarm_of_silent (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- A run gets to the terminator of `deferThrough_needed`. -/
theorem throughWorld_defines : throughWorld.Defines 9 :=
  Prog.defines_of_defRun (iv := []) (orc := []) (picks := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (by decide +kernel)

/-! ## Closures that escape

A closure that the function passes on, starts with `go`, or both calls and
defers may run at any point after it is made (`Prog.escRuns`). A read in its
body sees what reaches where it is made, and what each store after that
point left (`walkEscape`, `store.go:1839`, and `addStoresAfter`, `:2736`). -/

/-- ```go
var e *zerolog.Event
e = l.Info().Ctx(ctx)
g := func() { e.Msg("x") }
go g()
e = l.Info()
```
-/
def escWorld : Prog where
  ops := [.root true, opNew, opOn .logger "Info" 1, opOn .event "Ctx" 2, .store 0 3, .mkClosure 1,
          opOn .logger "Info" 1, .store 0 6, .load 0]
  blocks := [blk [] [] [0, 1, 2, 3, 4, 5, 6, 7] [], blk [] [] [8] [] true]
  escapes := [1]

/-- A closure that escapes reads what each store after it is made left: the
goroutine may run after `e = l.Info()`. -/
theorem storesAfter_needed :
    ({ Guards.real with storesAfter := false }).Unsound escWorld 8 ∧ escWorld.verdictAt 8 ≠ yes :=
  Guards.unsound_of_badRun [0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- ```go
var e *zerolog.Event
e = l.Info().Ctx(ctx)
g := func() { e.Msg("x") }
go g()
```
-/
def escFineWorld : Prog where
  ops := [.root true, opNew, opOn .logger "Info" 1, opOn .event "Ctx" 2, .store 0 3, .mkClosure 1, .load 0]
  blocks := [blk [] [] [0, 1, 2, 3, 4, 5] [], blk [] [] [6] [] true]
  escapes := [1]

/-- The tracer is silent on the terminator in the body of a closure that
escapes, and `silent_sound` says that each run gives it an event with
context, wherever the body runs. -/
theorem escFineWorld_fine : escFineWorld.verdictAt 6 = yes ∧ escFineWorld.AllFine 6 :=
  have h : escFineWorld.verdictAt 6 = yes := by decide +kernel
  ⟨h, silent_sound escFineWorld (by decide +kernel) h⟩

/-- ```go
for c {
    var e *zerolog.Event
    e = l.Info()
    e = l.Info().Ctx(ctx)
    go func() { e.Msg("x") }()
}
```
-/
def escLoopWorld : Prog where
  ops := [opNew, .root true, opOn .logger "Info" 0, .store 1 2, opOn .logger "Info" 0, opOn .event "Ctx" 4,
          .store 1 5, .mkClosure 4, .load 1]
  blocks := [blk [] [] [0] [1], blk [0, 2] [] [] [2, 3], blk [1] [] [1, 2, 3, 4, 5, 6, 7] [1], blk [1] [] [] [],
             blk [] [] [8] [] true]
  escapes := [4]

/-- A closure that escapes reads the variable it captured, and a store after
the loop makes the variable again is to the variable of the next run of the
loop (`Prog.leftFwd`): `e = l.Info()` there is not one that the goroutine
reads. Each goroutine logs with context, as `silent_sound` says of the tracer,
which is silent. Without the guard, the tracer reports it. -/
theorem loopStops_needed :
    ({ Guards.real with loopStops := false }).FalseAlarm escLoopWorld 8 ∧ escLoopWorld.verdictAt 8 = yes :=
  Guards.falseAlarm_of_silent (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- A run gets to the terminator of `loopStops_needed`. -/
theorem escLoopWorld_defines : escLoopWorld.Defines 8 :=
  Prog.defines_of_defRun (iv := []) (orc := []) (picks := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]) (by decide +kernel)

/-! ## A deferred closure that captures a variable declared in a loop

Each run of the loop defers a closure of its own, and at the return each body
reads the variable that its closure captured (`St.defers`). The tracer reads
such a variable as it reads one in a closure that escapes (`walkToRuns`,
`store.go:1926`). -/

/-- ```go
for {
    var e *zerolog.Event
    e = l.Info()
    defer func() { e.Msg("x") }()
    if c {
        e = l.Info().Ctx(ctx)
        return
    }
}
```
-/
def deferLoopWorld : Prog where
  ops := [opNew, .root true, opOn .logger "Info" 0, .store 1 2, .mkClosure 3, .deferFn 3,
          opOn .logger "Info" 0, opOn .event "Ctx" 6, .store 1 7, .load 1]
  blocks := [blk [] [] [0] [1], blk [0, 1] [] [1, 2, 3, 4, 5] [2, 1], blk [1] [] [6, 7, 8] [],
             blk [] [] [9] [] true]

/-- A deferred closure reads the variable declared in a loop that it captured,
as a closure that escapes does. The walk back from the return finds only
`e = l.Info().Ctx(ctx)`, which writes the variable of the last run of the loop.
The closure deferred on the first run reads its own variable, which holds
`l.Info()`: the run that goes round the loop once logs it with no context. -/
theorem loopDefer_needed :
    ({ Guards.real with loopDefer := false }).Unsound deferLoopWorld 9 ∧ deferLoopWorld.verdictAt 9 ≠ yes :=
  Guards.unsound_of_badRun [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- ```go
for c {
    var e *zerolog.Event
    e = l.Info()
    e = l.Info().Ctx(ctx)
    defer func() { e.Msg("x") }()
}
```
-/
def deferLoopFineWorld : Prog where
  ops := [opNew, .root true, opOn .logger "Info" 0, .store 1 2, opOn .logger "Info" 0, opOn .event "Ctx" 4,
          .store 1 5, .mkClosure 4, .deferFn 4, .load 1]
  blocks := [blk [] [] [0] [1], blk [0, 2] [] [] [2, 3], blk [1] [] [1, 2, 3, 4, 5, 6, 7, 8] [1],
             blk [1] [] [] [], blk [] [] [9] [] true]

/-- The tracer is silent on the terminator in a closure deferred on each run of
a loop, and `silent_sound` says that each body, at the return, reads a
variable that holds an event with context. -/
theorem deferLoopFineWorld_fine : deferLoopFineWorld.verdictAt 9 = yes ∧ deferLoopFineWorld.AllFine 9 :=
  have h : deferLoopFineWorld.verdictAt 9 = yes := by decide +kernel
  ⟨h, silent_sound deferLoopFineWorld (by decide +kernel) h⟩

/-- ```go
var e *zerolog.Event
e = l.Info().Ctx(ctx)
g := func() { e = l.Info() }
g()
e.Msg("x")
```
-/
def cloStoreWorld : Prog where
  ops := [.root true, opNew, opOn .logger "Info" 1, opOn .event "Ctx" 2, .store 0 3, .mkClosure 1,
          .callFn 1, .load 0, opOn .logger "Info" 1, .store 0 8]
  blocks := [blk [] [] [0, 1, 2, 3, 4, 5, 6, 7] [], blk [] [] [8, 9] [] true]

/-- **What it costs that a body stores nothing (`Prog.wfClo`).** The tracer does
not look for what a call of a closure writes: in `cloStoreWorld` it is silent,
and the run that calls `g` logs the event with no context that `g` stored.
This is the known limitation "Stores by a closure" (`docs/ARCHITECTURE.md`,
`testdata/src/zerolog/closures`). -/
theorem closureStore_needed :
    cloStoreWorld.wf = false ∧ cloStoreWorld.verdictAt 7 = yes ∧ ¬ cloStoreWorld.AllFine 7 :=
  ⟨by decide +kernel, by decide +kernel,
    Prog.not_allFine_of_badRun (iv := []) (orc := []) (picks := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
      (by decide +kernel)⟩

end ZerologLintCtx
