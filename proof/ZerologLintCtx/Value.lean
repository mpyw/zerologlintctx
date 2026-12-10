import ZerologLintCtx.Zerolog
import ZerologLintCtx.State

/-!
# What a value of the chain holds at run time

The ground the soundness theorem is stated on. A value of the chain, an
`Event`, a `Logger` or a `Context`, holds the sources that gave it a context
(`Sources`), or is a nil event. A call gives its value from what zerolog's
source says it does (`Entry.effect`, read in `Zerolog.lean`), not from what
`Classify` tells the tracer, so a call the tracer is wrong about is wrong
here too (`Entry.results`).

`traceEvent_ok` is the claim that each way the tracer follows a call is right
for what the call does: that is `entails_source` for the calls that set a
context, and `entails_receiver` for the ones the tracer follows to their
receiver. Both are over every entry of the catalog, and every state the
tracer can be in.
-/

namespace ZerologLintCtx

/-- What a value of the chain holds. `nil` is a nil event, which logs
nothing. `bits s` is a value that has the context that the sources `s`
gave. -/
inductive Val where
  | nil
  | bits (s : Sources)
  deriving DecidableEq, Repr

namespace Sources

/-- The sources in `a` or in `b`. -/
def union (a b : Sources) : Sources := ⟨a.event || b.event, a.context || b.context, a.stored || b.stored⟩

end Sources

namespace Val

/-- A value is fine for a trace that counts the sources `acc`: it is nil, which
logs nothing, or it has context from one of them. At a terminator `acc` is
every source. -/
def ok (acc : Sources) : Val → Prop
  | .nil => True
  | .bits s => Sources.meets acc s = true

instance (acc : Sources) (v : Val) : Decidable (v.ok acc) := by
  cases v <;> simp [ok] <;> infer_instance

/-- Every value there is, which a call that nothing is known of may give. -/
def all : List Val := .nil :: (List.range 8).map fun n => .bits (Sources.ofNat n)

end Val

namespace Entry

/-- The source of the context that a call of `e` sets, from what it is called
on (`Policy.sourceOf`), or from where it reads it (`Policy.stored`). -/
def sourceSet (e : Entry) : Sources :=
  match e.effect with
  | .returnsStored => Policy.stored
  | _ => Policy.sourceOf e.recv

/-- What a call of `e` gives, when it is called on the value `r`, given a
context that is fresh when `fresh` (`context.Background()` or `TODO()`). `none`
is no value of the chain: the call logs, or gives a value of another type, or
a value that nothing is known of.

* `Event.Ctx` and `Context.Ctx` set `ctx` (`event.go:499`, `context.go:232`),
  so the value has the source of the call, and a fresh context replaces the
  `ctx` of what it was called on. A value of the chain that came out of a
  `context.Context` (`stored`) is the analyzer's own policy, and stays.
* `Logger.Output` is a new Logger with no `ctx` (`log.go:263`), and the policy
  keeps what came out of a context.
* The receiver is returned, or a copy of it, by the rest of the calls that
  return a value of the chain. `Discard` returns `nil`. -/
def results (e : Entry) (fresh : Bool) (r : Val) : Option Val :=
  match e.effect with
  | .returnsSelf | .copiesSlot => some r
  | .setsSlot _ =>
    some (match r with
      | .nil => .nil
      | .bits b => if fresh then .bits (Sources.inter b Policy.stored)
                   else .bits (Sources.union b (Policy.sourceOf e.recv)))
  | .dropsSlot =>
    some (match r with
      | .nil => .nil
      | .bits b => .bits (Sources.inter b Policy.stored))
  | .returnsStored => some (if fresh then .bits Sources.empty else .bits Policy.stored)
  | .emptySlot => some (.bits Sources.empty)
  | .returnsNil => some .nil
  | _ => none

end Entry

/-- The states the tracer is in: every source counts, or only a logger stored in
a context. `Logger.Output` is the one call that narrows the sources, to `stored`
(`Zerolog.only_output_narrows`). -/
def TraceState.valid (st : TraceState) : Bool :=
  st.accepts == Sources.all || st.accepts == Entry.Policy.stored

/-- The states a trace of a value of the chain starts in. -/
def TraceState.states : List TraceState :=
  [ZType.event, .logger, .context].flatMap fun t =>
    [Sources.all, Entry.Policy.stored].map fun a => ⟨t, a⟩

/-- A call that sets a context gives a value that is fine for a trace that
counts its source, unless the context is fresh. -/
theorem entails_source :
    ∀ e ∈ catalog, ∀ st ∈ TraceState.states, e.result = st.typ → st.setsCtx e.expected = true →
      ∀ r ∈ Val.all, ∃ w, e.results false r = some w ∧ w.ok st.accepts := by
  decide +kernel

/-- A call that the tracer follows to its receiver gives a value that is fine
for the trace, when the receiver is fine for the state the tracer follows it
in, whether the context is fresh or not. -/
theorem entails_receiver :
    ∀ e ∈ catalog, ∀ st ∈ TraceState.states, e.result = st.typ → st.setsCtx e.expected = false →
      ∀ st', st.receiverState e.expected = some st' → ∀ fresh : Bool, ∀ r ∈ Val.all,
        r.ok st'.accepts → ∃ w, e.results fresh r = some w ∧ w.ok st.accepts := by
  decide +kernel

/-- A call that the tracer follows gives a value of the chain. -/
theorem results_some :
    ∀ e ∈ catalog, ∀ st ∈ TraceState.states, e.result = st.typ →
      (st.setsCtx e.expected = true ∨ st.receiverState e.expected ≠ none) →
      ∀ fresh : Bool, ∀ r ∈ Val.all, (e.results fresh r).isSome = true := by
  decide +kernel

/-- Every value is one of `Val.all`. -/
theorem Val.mem_all (v : Val) : v ∈ Val.all := by
  cases v with
  | nil => simp [Val.all]
  | bits s =>
    simp only [Val.all, List.mem_cons, List.mem_map, List.mem_range]
    refine Or.inr ⟨s.toNat, ?_, ?_⟩
    · rcases s with ⟨a, b, c⟩
      cases a <;> cases b <;> cases c <;> decide
    · rw [Sources.toNat_ofNat]

end ZerologLintCtx
