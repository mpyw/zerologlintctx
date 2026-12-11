import ZerologLintCtx.Adequate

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
at all: the real tracer is silent on the program, and `silent_sound` says
every path has context.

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
def Prog.badRun (p : Prog) (picks : List Nat) (r : Nat) : Bool :=
  match p.runPicks ⟨0, 0, 0, []⟩ picks with
  | none => false
  | some s =>
    match lookup s.log r with
    | none => false
    | some v => !decide (v.ok Sources.all)

theorem Prog.not_allFine_of_badRun {p : Prog} {picks : List Nat} {r : Nat}
    (h : p.badRun picks r = true) : ¬ p.AllFine r := by
  intro hfine
  unfold Prog.badRun at h
  cases hrun : p.runPicks ⟨0, 0, 0, []⟩ picks with
  | none => simp [hrun] at h
  | some s =>
    cases hl : lookup s.log r with
    | none => simp [hrun, hl] at h
    | some v =>
      simp only [hrun, hl, Bool.not_eq_true', decide_eq_false_iff_not] at h
      exact h (hfine s (Prog.runPicks_reach picks Reach.init hrun) v hl)

/-- A guard is needed when, without it, the tracer is silent for a
terminator that a run reaches with no context. The tracer with it is not. -/
theorem Guards.unsound_of_badRun {gd : Guards} {p : Prog} {r : Nat} (picks : List Nat)
    (hwf : p.wf = true) (hg : p.verdictAtG gd r = yes) (hbad : p.badRun picks r = true) :
    gd.Unsound p r ∧ p.verdictAt r ≠ yes :=
  ⟨⟨hg, Prog.not_allFine_of_badRun hbad⟩,
    fun h => Prog.not_allFine_of_badRun hbad (silent_sound p hwf h)⟩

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
def blk (preds : List Nat) (phis is succs : List Nat) : Block := ⟨preds, phis, is, succs⟩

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
theorem litAlt_needed :
    ({ Guards.real with litAlt := false }).FalseAlarm idWorld 5 ∧ idWorld.verdictAt 5 = yes :=
  Guards.falseAlarm_of_silent (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The parameter has context when every call passes an argument that has: `b`
has none. -/
theorem argsAll_needed :
    ({ Guards.real with argsAll := false }).Unsound idWorld 6 ∧ idWorld.verdictAt 6 ≠ yes :=
  Guards.unsound_of_badRun [0, 0, 0, 0, 0, 0] (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

end ZerologLintCtx
