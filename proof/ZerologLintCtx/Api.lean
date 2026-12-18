/-!
# What the tracer is told of a zerolog call

`internal/zerologapi/zerologapi.go`: the types of the chain, the kinds of
call, the sources of context, and `Method`, the answer `Classify` gives for
one function or method. `State.lean` is what the tracer does with it, and
`Zerolog.lean` is zerolog's own side, which `Classify` is compared with.
-/

namespace ZerologLintCtx

/-- `zerologapi.Type`, `zerologapi.go:19-31`: the zerolog types that carry the
context of a chain. `none` is any other type, or no type at all. -/
inductive ZType where
  | none
  | event
  | logger
  | context
  deriving DecidableEq, Repr

/-- `zerologapi.Kind`, `zerologapi.go:33-63`: what a call does in a chain. -/
inductive Kind where
  /-- Does nothing the trace follows. -/
  | other
  /-- Sets the context: a `Ctx`. -/
  | source
  /-- Returns another zerolog type made from its receiver. -/
  | handoff
  /-- Returns a value of its receiver's type. -/
  | chain
  /-- Ends an `Event` chain: a method of `Event` that returns nothing. -/
  | terminator
  /-- Logs without an `Event` chain, from a `Logger`. -/
  | directLog
  /-- Changes the `Logger` it runs on in place. -/
  | inPlaceUpdate
  /-- Returns `nil`, whatever it is called on: `Event.Discard`. -/
  | nil
  deriving DecidableEq, Repr

/-- `zerologapi.Sources`, `zerologapi.go:64-80`: a set of the calls that give
a value its context. -/
structure Sources where
  /-- `Event.Ctx(ctx)`. -/
  event : Bool
  /-- `Context.Ctx(ctx)`. -/
  context : Bool
  /-- `zerolog.Ctx(ctx)` or `log.Ctx(ctx)`. -/
  stored : Bool
  deriving DecidableEq, Repr

namespace Sources

/-- No source. -/
def empty : Sources := ⟨false, false, false⟩

/-- `AllSources`. -/
def all : Sources := ⟨true, true, true⟩

/-- `a & b`. -/
def inter (a b : Sources) : Sources := ⟨a.event && b.event, a.context && b.context, a.stored && b.stored⟩

/-- `a & b != 0`. -/
def meets (a b : Sources) : Bool := !(inter a b == empty)

/-- The bits Go keeps: `SourceEvent` is 1, `SourceContext` 2, `SourceStored` 4. -/
def toNat (a : Sources) : Nat :=
  (if a.event then 1 else 0) + (if a.context then 2 else 0) + (if a.stored then 4 else 0)

def ofNat (n : Nat) : Sources := ⟨n % 2 == 1, n / 2 % 2 == 1, n / 4 % 2 == 1⟩

theorem toNat_ofNat (a : Sources) : ofNat (toNat a) = a := by
  rcases a with ⟨_, _, _⟩ <;> decide +revert

theorem ofNat_toNat {n : Nat} (h : n < 8) : toNat (ofNat n) = n := by
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem inter_comm (a b : Sources) : inter a b = inter b a := by
  rcases a with ⟨_, _, _⟩ <;> rcases b with ⟨_, _, _⟩ <;> decide +revert

end Sources

/-- `zerologapi.Method`, `zerologapi.go:82-103`: what `Classify` tells of a
function or method. `sameAsRecv` is `SameAsRecv`. -/
structure Method where
  kind : Kind
  recv : ZType
  result : ZType
  keeps : Sources
  sameAsRecv : Bool
  source : Sources
  deriving DecidableEq, Repr

end ZerologLintCtx
