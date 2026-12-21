import ZerologLintCtx.Prog

/-!
# The abstract domain of the redesign (#454)

`docs/REDESIGN.md` remodels the analyzer as a forward abstract
interpretation: at each program point, what each SSA value may hold, what
each abstract cell may hold, and the context state of each abstract
object. This file is that domain as Lean definitions, and the soundness
statement the redesign asks for. It is step 2 of the migration in the
redesign, with the step 4 refinement the shadow measurement asked for:
an unknown object per unknown origin — a parameter, in `Prog` — instead
of one unknown object per type, a store to its cell strong on itself and
weak on every cell it may alias, and a store to a known allocation site
weak on the unknown objects of its type. The proof is in
`AbstractSound.lean`, lemma by lemma; preservation of its invariant
by each concrete step, and with it the soundness statement as a
theorem, is the remaining part. The Go prototype is written against
these definitions; a transfer rule that is not here does not go into
the prototype.

What is here, in order:

* Abstract objects, tokens, cells and provenance sets, as the redesign
  defines them. A set is a predicate: the domain is finite in a program,
  and the Go prototype keeps finite sets, but the definitions do not need
  a representation, and the least fixpoint below is an intersection of
  pre-fixpoints, which predicates give directly.
* The abstract state, its join and order, and the transfer of each
  instruction form of `Prog`. A zerolog call is transferred by
  `Entry.effect`, what zerolog's source says the body does
  (`Zerolog.lean`), not by `Entry.expected`, what the analyzer is told.
* The flow equations over program points and their least fixpoint
  (`abstractStates`): sequential flow, Phis on the edge that enters a
  block, a called closure's body entered from its calls and left to the
  point after each call, a deferred closure's body entered from the
  returns, and an escaping closure's body entered from every point and
  left to every point, which is the interference the redesign describes.
* A concrete semantics that can alias (`CStep`, `CReach`), beside `Prog`
  rather than in it. `Prog` gives each root its own cells and reads a
  value as a snapshot of its chain (`Entry.results`), so two pointer
  parameters that may be equal, a `Ctx` call in place on an event another
  variable holds, a call that writes memory it was given, and a closure
  that writes what it captures are not runs of `Prog.step` as the
  redesign needs them. Changing `Op` would break every proof that reads
  it, so the concrete semantics here is a second run relation over the
  same `Prog` shape: values are nil, an object, an address, a context or
  a closure; the heap holds the context state of each object, which
  `Event.Ctx` and `Event.Discard` change in place; a cell is an instance
  and a path, and two pointer parameters may hold the address of one
  instance; a closure value captures the addresses of the variables it
  was made over, so a deferred closure made in a loop reads the instance
  of its own iteration, and its body may store. The ghost of
  `InPlaceGhost.lean` — which event each value is, and the state of each
  event — is the heap here, for every instruction form, not an overlay
  on the in-place fragment.
* The soundness statement (`Soundness`), as a `Prop` definition, with
  the exporter's shape (`Shape`) and the receiver type discipline
  (`ReceiverTyped`) as hypotheses. It is not a theorem yet: the proof
  is step 5 of the migration, in `AbstractSound.lean`. Stating it as
  a definition keeps `proof/verify.sh` as it is — every file imported
  and built, no escape hatch, every theorem on the standard axioms —
  where an unproved theorem would fail it. When the preservation
  proof lands, the statement becomes a theorem of the same shape, or
  the shape changes with the reason recorded here.

The hypotheses the statement rests on are named where they are used.
Some are in the concrete semantics by construction, and are hypotheses
about Go and zerolog, not about `CStep`: a deferred call runs at a
return, and no panic runs it earlier (the limitation "Panics", and
`deferredClosure_returns_needed`); a sent event keeps its context, as
the oracle assumes by disabling the pool, so a terminator changes no
heap state; the `fresh` flag of a call says whether its context argument
must be `context.Background()` or `TODO()`, and a call with the flag
clear is given a context that is not fresh; `Entry.effect` is what the
call does to the context, so a marshaler or a `MsgFunc` argument that
logs or writes is outside the model. The program shape is `Prog.wf`, as
in #404, which refuses a struct stored whole and a closure made in a
closure, among the rest of `Prog.wfClo`; the concrete semantics allows
the nested closure, and the abstract flow over-approximates it, but the
statement is only made for `Prog.wf` programs of the shape `Shape`
records and with receivers of the type `ReceiverTyped` records. A
closure is entered only where its own `mkClosure` holds it, and its
snapshot holds only the roots its body captures, each the address of
the captured variable: a closure an unseen call fabricates, or a
captured event read by value from a snapshot, would log without the
context in a state the flow calls silent, so the exporter must keep
a closure called, deferred or run only where it sees the
`MakeClosure` itself and a captured variable read by a load through
its root, as `Shape` and `CStep` record.

The per-origin unknown objects rest on hypotheses of their own, about
the correspondence between a run and the abstract objects, which the
proof's concretization relation must discharge or the exporter and the
Go domain must keep:

* **May-alias is complete.** `mayAlias` over-approximates concrete
  aliasing: two abstract objects that one concrete object can be, on
  some run, are the same abstract object or `mayAlias` holds of them.
  In particular the type an object is given (`objTy`, and the `ATy` of
  an unknown object) is sound: objects of different `ATy` never alias,
  so a type the domain tells apart must be a type Go tells apart, and
  two allocation sites never alias, so a site object is one allocation
  site and not a summary of several. A global, a value read from a
  channel or a map, and a value an unseen call returns are unknown
  origins like a parameter only when they are given an origin and a
  type that keep this true.
* **An unknown origin is one instance.** The object of an unknown
  origin stands for the one concrete object that origin gives, for the
  whole run, as a parameter does. That is what its strong update
  rests on: a store through it overwrites that instance's cell, and
  the may-alias cells keep the weak write. An origin that summarizes
  many instances — a value received or returned in a loop, read from
  a global that other code writes — is a site-like summary, and a
  strong update on it needs the site conditions (`strongStore`,
  `strongObject`) instead, or the origin must be split. In `Prog` the
  only unknown origin is a pointer parameter (`Op.root false`), which
  is one instance by construction.
* **Every write weak-writes its aliases.** A store, an in-place `Ctx`
  or `Discard`, `Logger.UpdateContext` and the havoc of an unseen call
  are the writes the domain models, and each joins what it writes into
  every may-alias cell or object, which is what lets a load read its
  own cell alone. A write the domain does not model — through an
  address passed to an unseen call, by a goroutine or a closure the
  flow does not join, by another function through a global — must
  havoc what it can reach and its aliases, or the program is outside
  the statement. Summary application in the Go domain is such a
  write: joining a summary's may-writes into the caller's cells
  without their may-alias cells would break this, however the summary
  itself was computed.

What `Prog` cannot say yet is recorded at the definition it limits: it
has no branch condition, so nil-check refinement (`refineNil`) is
defined but not applied; it has no type on a root or an unknown value,
so every pointer parameter is an unknown origin of the one untyped
`other 0` — each parameter its own object, all of them may-aliasing
each other and every variable the function makes, which is the sound
direction and the precision a typed program would recover — and an
unknown value of the chain (`Op.unknown`, a parameter event or what an
unseen call returns) is still the unknown token, not an unknown object
of its origin, so the strong provenance update an unknown object
allows (`strongProvObject`) is not reached for it in this shape; it
has no context value, so a call carries the `fresh` flag where the
domain carries a `CtxVal`; a func literal is only the one that returns
its parameter (`Op.litParam`, `Op.litCall`), where the redesign has a
summary for every literal and declared function of the package, and an
unseen call is `Op.unknown`, which havocs what the state can reach and
its aliases; its arguments are not in the program, so an address or an
event passed to one is an escape the strong-update predicates cannot
see, and the exporter must refuse or havoc such a program. A deferred
terminator is a terminator in a deferred closure's body in this shape;
a `defer` of a terminator call itself, which the exporter for the
in-place model gives as a call where it is deferred, needs a form of
its own before the statement speaks about it, since it logs at the
return.
-/

namespace ZerologLintCtx

namespace Abstract

/-! ## Abstract objects, tokens and cells

An abstract object stands for the concrete objects one allocation site
makes, over every run and every iteration of a loop, or, for a value
the analysis cannot see made — a parameter, a global, a value an unseen
call returns — the unknown object of that origin, one per origin, not
one per type. Two pointer parameters of one type hold different
unknown objects that may alias (`mayAlias`), so a store through one is
strong on its own cell, which a read through the same parameter sees
alone, and weak on the other's cell, which a read through the other
joins (#453). That is the precision the one unknown object per type
gave up, bought with the weak writes. -/

/-- The type of an abstract object, for may-alias. `other k` is a type
the chain does not follow — a struct, a slice, a map, a channel — told
apart by `k`, so two parameters of different such types do not alias.
`Prog` gives no type to a root, so the transfer below uses `other 0`
for every pointer parameter and for every variable the function makes:
all of them may alias, which is the sound direction and the precision
a typed program would recover. -/
inductive ATy where
  | event
  | logger
  | context
  | other (k : Nat)
  deriving DecidableEq, Repr

/-- An abstract object: the objects the instruction `x` makes — a zerolog
call that makes an event, a Logger or a Context, a variable or slice
that is made (`Op.root`), a closure that is made — or the unknown
object of the origin `origin`, of type `ty`: the one concrete object
that origin gives, a parameter's pointee in `Prog`, where `origin` is
the parameter's id. A chain method of `Event` returns its receiver and
makes nothing; a method of `Logger` or `Context` returns a copy and
makes the object of its own call site. -/
inductive AObj where
  | site (x : Nat)
  | unknown (origin : Nat) (ty : ATy)
  deriving DecidableEq, Repr

/-- Whether an object is an unknown object, of an origin the analysis
cannot see made. -/
def AObj.isUnknown : AObj → Bool
  | .unknown _ _ => true
  | .site _ => false

/-- A cell: a place that holds an abstract value and can be written. A
field or element of an abstract object, a local variable, a captured
variable and a global are cells; a cell of an unknown object is a cell
like any other, so a field of a caller's struct is tracked, one cell
per parameter that may hold the struct, joined by the weak writes of
the parameters that may alias it. The path is the selections from the
object, as `Place.path` is from a root. -/
structure ACell where
  obj : AObj
  path : List Sel
  deriving DecidableEq, Repr

/-- What a value may hold, one of: the nil event or a nil pointer; an
abstract object; the address of a cell, which is what a pointer value
holds and what a store writes through and a load reads through; or a
value the analysis cannot see, as a caller's event read without its
identity, what a channel of unknown origin holds, or what an unseen
call returns. A value that may hold `unknown` is reported at a
terminator. -/
inductive Token where
  | nil
  | obj (o : AObj)
  | addr (c : ACell)
  | unknown
  deriving DecidableEq, Repr

/-- The type of an object, read from the program: an unknown object's
own type; the result type of a zerolog call, for its site; `other 0`
for a variable the function makes, the untyped type of a pointer
parameter, so the two may alias; and `other x` for a closure and
anything else, told apart by its site, since a closure is not a value
a parameter of another type holds. -/
def objTy (p : Prog) : AObj → ATy
  | .unknown _ ty => ty
  | .site x =>
    match p.ops[x]? with
    | some (.call ei _ _) =>
      match catalog[ei]? with
      | some e =>
        match e.result with
        | .event => .event
        | .logger => .logger
        | .context => .context
        | .none => .other x
      | none => .other x
    | some (.root true) => .other 0
    | _ => .other x

/-- Two abstract objects may be one concrete object: they are different
objects of one type, and at least one of them is an unknown object.
Two unknown objects of one type may alias, as two parameters may hold
one pointer; an unknown object and an allocation site of its type may
alias, as a value of unknown origin may be an object a known site
made, escaped and come back; two sites never alias, as two allocation
sites make different objects, and one site is one object over every
iteration. The relation is symmetric by construction. That it
over-approximates concrete aliasing — that objects it tells apart
never alias — is the hypothesis named in the header. A write to one
object weak-writes every object it may alias (`storeTokens`,
`callTransfer`, `havoc`), which is what the relation is for. -/
def mayAlias (p : Prog) (o o' : AObj) : Bool :=
  o != o' && objTy p o == objTy p o' && (o.isUnknown || o'.isUnknown)

/-- Two parameters of one type may alias; a parameter and a variable
the function makes may alias, `Prog` giving neither a type; two
variables never do; and neither do parameters of different types. -/
example : mayAlias { ops := [.root true, .root true], blocks := [] }
    (.unknown 2 (.other 0)) (.unknown 3 (.other 0)) = true := rfl

example : mayAlias { ops := [.root true, .root true], blocks := [] }
    (.unknown 2 (.other 0)) (.site 0) = true := rfl

example : mayAlias { ops := [.root true, .root true], blocks := [] }
    (.site 0) (.site 1) = false := rfl

example : mayAlias { ops := [.root true], blocks := [] }
    (.unknown 1 .event) (.unknown 2 .logger) = false := rfl

/-! ## Provenance

Each abstract event or Logger object has a context state: the set of
provenances it may have at this point, where the context of the concrete
object came from. The first three are the `Sources` of `zerologapi`;
the rest are what a source set cannot say. -/

/-- Where the context of a concrete object came from. -/
inductive Provenance where
  /-- Made from a Logger with no context, and no `Ctx` call since. -/
  | none
  /-- `Event.Ctx(ctx)` with a context that is not fresh. -/
  | event
  /-- `Context.Ctx(ctx)`, carried into the Logger and its events. -/
  | context
  /-- `zerolog.Ctx(ctx)` or `log.Ctx(ctx)`: the Logger stored in the
  context. A policy of the analyzer (`Entry.Policy.stored`), kept past
  `Logger.Output` and past a fresh `Ctx` call, as `Entry.results` has
  it. -/
  | stored
  /-- A `Ctx` call given `context.Background()` or `context.TODO()`. -/
  | fresh
  /-- `Event.Discard` ran on it; it logs nothing. -/
  | disabled
  /-- An unknown origin's object, or one an unseen call may have
  changed. The provenance every unknown object starts with. -/
  | unknown
  deriving DecidableEq, Repr

/-- A set of provenances, read as "may be any of these". The empty set is
an object that is not made on any path that reaches the point. -/
abbrev ProvSet := Provenance → Prop

/-- The union of two provenance sets: the join of two context states. -/
def ProvSet.union (a b : ProvSet) : ProvSet := fun q => a q ∨ b q

/-- One provenance alone. -/
def ProvSet.single (q : Provenance) : ProvSet := fun r => r = q

/-- No provenance: the bottom context state. -/
def ProvSet.empty : ProvSet := fun _ => False

/-- Every provenance: the top context state. -/
def ProvSet.all : ProvSet := fun _ => True

/-- An object must have context when its state is a non-empty subset of
`{event, context, stored}`: on every run that made it, it carries the
context, and no run disabled it. A state that joins `disabled` with a
source is not must-context here, and is not `disabled` alone either, so
it is reported; that is the verdict the redesign states, and the
precision it gives up is recorded there. -/
def MustContext (ps : ProvSet) : Prop :=
  (ps .event ∨ ps .context ∨ ps .stored) ∧
    ¬ps .none ∧ ¬ps .fresh ∧ ¬ps .disabled ∧ ¬ps .unknown

/-- An object whose state is `disabled` alone logs nothing. Joined with
another provenance, some runs log and some do not, and the ones that log
are judged by the other provenance, which is why this is alone. -/
def DisabledAlone (ps : ProvSet) : Prop :=
  ps .disabled ∧ ¬ps .none ∧ ¬ps .event ∧ ¬ps .context ∧
    ¬ps .stored ∧ ¬ps .fresh ∧ ¬ps .unknown

/-- The provenance of a source of `Sources`, when it is set. -/
def provOfSource : ZType → Provenance
  | .event => .event
  | .context => .context
  | _ => .stored

/-- Whether a context argument may be fresh, may be another context, or
both. `context.Background()` and `context.TODO()` are `fresh`; a
parameter, a global and a call the analysis cannot see are `other`; a
Phi, a load and a conversion join. `Prog` carries the answer as the
`fresh` flag of a call, which `ctxOfBool` reads as one of the two
singletons; the join of the two is what a typed program would give a
Phi of a fresh and another context, and the transfers below are stated
for it: a `Ctx` call adds the source when the argument may be another
context and `fresh` when it may be fresh, and is taken to replace the
context only in the derived state of a new object, or where an
in-place update is strong (`strongProvObject`), never by removing a
provenance a summary object or a may-alias may still have. -/
inductive CtxKind where
  | fresh
  | other
  deriving DecidableEq, Repr

/-- An abstract context value: the kinds it may be. -/
abbrev CtxVal := CtxKind → Prop

/-- The context value the `fresh` flag of a `Prog` call stands for. -/
def ctxOfBool (fresh : Bool) : CtxVal :=
  fun k => k = if fresh then .fresh else .other

/-! ## The abstract state -/

/-- An abstract value: the tokens a value or a cell may hold. -/
abbrev AVal := Token → Prop

/-- The abstract state at a program point: what each SSA value may hold,
what each cell may hold, the context state of each object, what each
context value may be, and which values are defined on some path that
reaches the point. Definedness is what an unseen call may havoc: the
objects and cells the defined values reach, and their may-aliases. A
value that is not defined holds the tokens its definition would give
it — an address of a variable
not yet made, the arguments of a func literal not yet called — and
those tokens alone do not make the variable reachable. -/
structure AState where
  vals : Nat → AVal
  cells : ACell → AVal
  prov : AObj → ProvSet
  ctx : Nat → CtxVal
  defs : Nat → Prop

namespace AState

/-- The bottom state: no path reaches the point. -/
def bot : AState :=
  { vals := fun _ _ => False, cells := fun _ _ => False,
    prov := fun _ _ => False, ctx := fun _ _ => False,
    defs := fun _ => False }

/-- The top state: every token, provenance and definition. -/
def top : AState :=
  { vals := fun _ _ => True, cells := fun _ _ => True,
    prov := fun _ _ => True, ctx := fun _ _ => True,
    defs := fun _ => True }

/-- The join of two states is pointwise union: of the tokens each value
and cell may hold, and of the provenances of each object. The domain is
finite in a program — finitely many sites, unknown origins, cells,
tokens and provenances, one unknown object per origin notwithstanding —
and every transfer below is monotone under weak updates, the strong
updates being confined to a cell or object whose value after the
update does not depend on the value before it, so the least fixpoint
is reached by iterating to stability and no widening is needed; the
definition of the fixpoint does not need the iteration, and the proof
that the iteration reaches it is the prototype's termination argument,
not a guard. -/
def join (a b : AState) : AState :=
  { vals := fun v t => a.vals v t ∨ b.vals v t,
    cells := fun c t => a.cells c t ∨ b.cells c t,
    prov := fun o q => a.prov o q ∨ b.prov o q,
    ctx := fun v k => a.ctx v k ∨ b.ctx v k,
    defs := fun v => a.defs v ∨ b.defs v }

/-- One state is below another when everything it may hold, the other
may hold too. -/
def le (a b : AState) : Prop :=
  (∀ v t, a.vals v t → b.vals v t) ∧
  (∀ c t, a.cells c t → b.cells c t) ∧
  (∀ o q, a.prov o q → b.prov o q) ∧
  (∀ v k, a.ctx v k → b.ctx v k) ∧
  (∀ v, a.defs v → b.defs v)

/-- The join of a list of states. -/
def joinList (l : List AState) : AState := l.foldl join bot

/-- The intersection of a set of states, pointwise. The least fixpoint
below is the intersection of the pre-fixpoints; over no state it is the
top state, which is silent at no terminator. -/
def inf (S : AState → Prop) : AState :=
  { vals := fun v t => ∀ s, S s → s.vals v t,
    cells := fun c t => ∀ s, S s → s.cells c t,
    prov := fun o q => ∀ s, S s → s.prov o q,
    ctx := fun v k => ∀ s, S s → s.ctx v k,
    defs := fun v => ∀ s, S s → s.defs v }

/-- `s` with the value of `x` replaced, and `x` defined. A value is
computed once its operands are; the join over paths is where the tokens
of the paths meet, so a transfer replaces and the flow joins. -/
def setVal (s : AState) (x : Nat) (v : AVal) : AState :=
  { s with vals := fun y t => if y = x then v t else s.vals y t,
           defs := fun y => s.defs y ∨ y = x }

/-- `s` with the context value of `x` replaced. -/
def setCtx (s : AState) (x : Nat) (v : CtxVal) : AState :=
  { s with ctx := fun y k => if y = x then v k else s.ctx y k }

/-- `s` with provenances joined into the state of `o`. An object is a
summary over the runs and iterations that made it, so a call that makes
it again, or changes it in place on one path, joins: what another run
left there is still may-be. The weak provenance write of an in-place
call is this join into the receiver's objects and every object they
may alias, in `callTransfer`. -/
def joinProv (s : AState) (o : AObj) (ps : ProvSet) : AState :=
  { s with prov := fun o' q => s.prov o' q ∨ (o' = o ∧ ps q) }

/-- `s` with tokens joined into a cell: a weak update, the write a
store makes into every cell it may write but the one it strongly
updates — the cells of the objects its address may alias, and the
summary cells of its own object. What the cell held stays, because
another run, another iteration or another alias may still read it.
Weak updates are what make the transfers monotone, and what catches a
store through a pointer that may alias the one a read goes through
(#453), now that the two pointers hold different objects. -/
def joinCell (s : AState) (c : ACell) (v : AVal) : AState :=
  { s with cells := fun c' t => s.cells c' t ∨ (c' = c ∧ v t) }

/-- `s` with a cell holding only `v`: a strong update, allowed only
where `strongStore` says the cell is the one concrete cell the store
writes — of a variable that has not escaped and is not captured, or of
an unknown origin, whose one instance the store overwrites while the
may-alias cells keep the weak write. Everywhere else, weak. -/
def setCell (s : AState) (c : ACell) (v : AVal) : AState :=
  { s with cells := fun c' t => if c' = c then v t else s.cells c' t }

end AState

theorem AState.le_refl (s : AState) : s.le s :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ h => h⟩

theorem AState.bot_le (s : AState) : AState.bot.le s :=
  ⟨fun _ _ h => h.elim, fun _ _ h => h.elim, fun _ _ h => h.elim,
   fun _ _ h => h.elim, fun _ h => h.elim⟩

theorem AState.le_join_left (a b : AState) : a.le (a.join b) :=
  ⟨fun _ _ h => Or.inl h, fun _ _ h => Or.inl h, fun _ _ h => Or.inl h,
   fun _ _ h => Or.inl h, fun _ h => Or.inl h⟩

theorem AState.le_join_right (a b : AState) : b.le (a.join b) :=
  ⟨fun _ _ h => Or.inr h, fun _ _ h => Or.inr h, fun _ _ h => Or.inr h,
   fun _ _ h => Or.inr h, fun _ h => Or.inr h⟩

/-- The tokens a state can reach from its defined values, through the
every cell of an object their addresses name, and of every object
it may alias, at any path: an unseen call given a pointer to a
struct reaches every field, not only the field the address names.
What an unseen call may havoc, and what a store through an unknown
address may write. -/
inductive ReachTok (p : Prog) (s : AState) : Token → Prop where
  | val {v : Nat} {t : Token} : s.defs v → s.vals v t → ReachTok p s t
  | cell {c q : ACell} {t : Token} : ReachTok p s (.addr c) →
      (q.obj = c.obj ∨ mayAlias p c.obj q.obj = true) →
      s.cells q t → ReachTok p s t

/-- The state at the entry of the function. A pointer parameter holds
the address of its own unknown object, one per parameter, whose cells
hold the unknown token, what the caller left, and whose provenance is
`unknown`. A global is an unknown origin of its own, the same way.
Everything else is bottom until a path makes it, but a site
object's provenance is `none` from the entry: the object a call
makes, a variable and a closure are plain until a write the
analysis sees gives them context, and a weak in-place write
through an alias joins its source into that `none`, never into
an empty provenance, which the source alone would make
must-context for an object the call did not run on. The unknown
token in
every cell of an unknown object is what a load reads before any store,
and what the first strong store through that parameter replaces in its
own cell while the may-alias cells keep it, joined with what was
stored. -/
def initialState : AState :=
  { AState.bot with
    cells := fun c t => c.obj.isUnknown = true ∧ t = .unknown,
    prov := fun o q =>
      (o.isUnknown = true ∧ q = .unknown) ∨
      (o.isUnknown = false ∧ q = .none) }

/-! ## Addresses, places and strong updates

An address value is read from the chain of `fieldAddr` and `indexAddr`
that names it, as `Prog.place` reads a place. The value of such an id is
derived at every point from the value of its base, because it is not an
instruction: a Phi of pointers, a pointer read from memory and a pointer
parameter are values like any other, and selecting a field of one is the
address of that field of each object it may hold. -/

/-- The address tokens a selection from the tokens `v` gives. Selecting
from the unknown token is unknown; selecting from nil is nil, and a load
or store through it is havoc in the transfers below, as a dereference
of a nil pointer does not return. -/
def selTokens (v : AVal) (sel : Sel) : AVal := fun t =>
  (∃ c, v (.addr c) ∧ t = .addr ⟨c.obj, c.path ++ [sel]⟩) ∨
  (∃ o, v (.obj o) ∧ t = .addr ⟨o, [sel]⟩) ∨
  (v .unknown ∧ t = .unknown) ∨
  (v .nil ∧ t = .nil)

/-- The tokens an id that is not an instruction holds, derived from the
state: a pointer parameter or a variable the function makes holds the
address of its object — the unknown object of its own origin for a
parameter, of the untyped `other 0`, since `Prog` gives it no type,
and its own site for a variable — a field or element address selects
from its base, and the parameter of a func literal holds what its
calls pass, joined over every call, which is the context-insensitive
summary the redesign
starts from. Any other id derives nothing; its value is set by the
transfer of its instruction and carried by the flow. -/
def derivedVals (p : Prog) (s : AState) (x : Nat) : AVal :=
  match p.ops[x]? with
  | some (.root true) => fun t => t = .addr ⟨.site x, []⟩
  | some (.root false) => fun t => t = .addr ⟨.unknown x (.other 0), []⟩
  | some (.fieldAddr b k) => selTokens (s.vals b) (.fld k)
  | some (.indexAddr b ix) => selTokens (s.vals b) (.elem ix)
  | some (.litParam args) => fun t => ∃ a ∈ args, s.vals a t
  | _ => fun _ => False

/-- Which derived ids are defined: a pointer parameter from the entry, a
field or element address when its base is, and a func literal's
parameter when a call passes it. A variable the function makes is
defined by its instruction, not here, so its address token alone does
not make its cell reachable before it is made. -/
def derivedDefs (p : Prog) (s : AState) (x : Nat) : Prop :=
  match p.ops[x]? with
  | some (.root false) => True
  | some (.fieldAddr b _) => s.defs b
  | some (.indexAddr b _) => s.defs b
  | some (.litParam args) => ∃ a ∈ args, s.defs a
  | _ => False

/-- The context values a derived id holds: a func literal's parameter
holds the context values its calls pass. -/
def derivedCtx (p : Prog) (s : AState) (x : Nat) : CtxVal :=
  match p.ops[x]? with
  | some (.litParam args) => fun k => ∃ a ∈ args, s.ctx a k
  | _ => fun _ => False

/-- The derived part of a state, joined into the flow at every point.
Joining, not replacing, is what makes the equations monotone; the
tokens of a derived id only grow as its base grows. -/
def derivedState (p : Prog) (s : AState) : AState :=
  { AState.bot with vals := derivedVals p s, ctx := derivedCtx p s,
                    defs := derivedDefs p s }

/-- How much of the cell `q` a store to the cell `c` writes.
`Place.cover` of their paths, which is kept from the tracer's model
because it is what strong and weak updates ask: two fields or two
constant elements are one cell or disjoint, an element at a parameter
is the same element wherever it is met, and any other pair of elements
may be one. Of one object, that is the answer. Of two objects that may
alias, the answer is capped at `may`: the store writes `q` when the
two are one concrete object, and does not when they are two, so it is
a weak write into `q`, never the strong update, however exact the
paths are. Of two objects that do not may-alias — two variables the
function makes, a variable and a parameter of a type it cannot be —
nothing. A store weak-writes every cell it covers but `none`, which
is every may-alias cell at a path the store may write; a load then
reads its own cell alone (`loadTokens`), because every store that may
have written the concrete cell has weak-written the abstract one. -/
def cellCover (p : Prog) (c q : ACell) : Cover :=
  if c.obj = q.obj then Place.cover ⟨0, c.path⟩ ⟨0, q.path⟩
  else if mayAlias p c.obj q.obj then
    if Place.cover ⟨0, c.path⟩ ⟨0, q.path⟩ = .none then .none else .may
  else .none

/-- The block an instruction is in, when it is in one. -/
def defBlock (p : Prog) (x : Nat) : Option Nat := (p.pointOf x).map (·.1)

/-- A variable is captured when a closure body loads or stores through
an address of it: go/ssa gives the body the address of each variable it
captures, and the body reads it by the id of the variable in the
function that makes it. -/
def captured (p : Prog) (r : Nat) : Bool :=
  (List.range p.blocks.length).any fun b =>
    p.cloOf b && (((p.blocks[b]?).map (·.instrs)).getD ([] : List Nat)).any fun (x : Nat) =>
      match p.ops[x]? with
      | some (.load a) => (p.place a).any (·.root == r)
      | some (.store a _) => (p.place a).any (·.root == r)
      | _ => false

/-- The address of a variable escapes when it is used as a value: stored,
passed to a call or a func literal, or returned through a Phi. What is
left is an address only selected from, loaded through and stored
through, in the function that made the variable. -/
def addrEscapes (p : Prog) (r : Nat) : Bool :=
  p.ops.any fun
    | .store _ v => v == r
    | .call _ (some v) _ => v == r
    | .litCall _ v => v == r
    | .litParam args => args.contains r
    | .phi edges => edges.contains r
    | _ => false

/-- Whether a path names one exact cell: fields, constant elements
and elements at a parameter index, which is one value wherever it is
met. An element at a computed index is not exact, since its summary
cell is every element the index may name; a store there is weak, into
its own summary cell and every cell it may cover. -/
def exactPath (path : List Sel) : Bool :=
  path.all fun sel => match sel with
    | .fld _ => true
    | .elem (.const _) => true
    | .elem (.once _) => true
    | .elem .many => false

/-- The cell a store at the address `a` may strongly update, when there
is one: the place the address names outright — not a Phi of pointers
and not a pointer read from memory, either of which may hold another
cell on the run that stores, and whose store is weak into every cell
it may cover — at an exact path (`exactPath`), of one of two roots:

* A variable the function makes, in a block no path returns to, whose
  address does not escape and which no closure captures. Then the
  summary cell is the one concrete cell, the store writes it on every
  run that reaches the store, and no deferred or escaping closure
  reads the instance an earlier iteration left, so what was there is
  gone. The store still weak-writes the unknown objects of its type:
  a value of unknown origin may be this variable, escaped and come
  back, and a read through it must join what was stored.
* A pointer parameter, the unknown object of its origin. The origin
  is one instance for the whole run (the hypothesis in the header),
  so the store overwrites that instance's cell whatever else holds
  the pointer — captured by a closure, escaped to a call, stored in
  memory, written in a loop — and what was there is gone from a read
  through this parameter. No condition is asked of capture, escape or
  loop, because each of those writes is itself a transfer: a store
  through another holder weak-writes this cell, an unseen call that
  was given the address havocs it and its aliases, and a closure's
  writes join the flow at their points. What keeps the other holders
  sound is the weak write into their cells, the may-alias cells of
  `cellCover`, which `storeTokens` makes before it replaces this one.
  This is the store the shadow measurement was about: `*p = …` read
  back through `p` no longer joins what the caller left there.

The transfer also asks that the address hold that cell's token alone,
so a state in which the address may hold another cell stores weakly.
This predicate is stated once, here; the proof takes it as the
condition above, and each way it can fail — an escaped or captured
variable, a variable made in a loop, a computed index, an address that
may hold another cell, an unknown origin that summarizes many
instances — is a program on which a strong update reports nothing for
a terminator that logs without the context, which is the
counterexample the redesign asks to keep beside it. -/
def strongStore (p : Prog) (a : Nat) : Option ACell :=
  match p.place a with
  | some ⟨r, path⟩ =>
    if !(exactPath path) then none
    else
      match p.ops[r]? with
      | some (.root true) =>
        if !(captured p r) && !(addrEscapes p r) &&
            (match defBlock p r with
             | some b => !(p.following b).contains b
             | none => false)
        then some ⟨.site r, path⟩
        else none
      | some (.root false) => some ⟨.unknown r (.other 0), path⟩
      | _ => none
  | none => none

/-- The value `x` escapes when it is stored or passed to a func
literal, where another run, a later iteration or a closure may hold
the object it is after the point that changes it. A Phi edge and a call
receiver do not escape it: they hold the same object, and a change in
place is a change to that object. -/
def objEscapes (p : Prog) (x : Nat) : Bool :=
  p.ops.any fun
    | .store _ v => v == x
    | .litCall _ v => v == x
    | .litParam args => args.contains x
    | _ => false

/-- The object the instruction `x` makes may be strongly updated: it is
made in a block no path returns to, so it is not the summary of the
events of every iteration, and its value does not escape, so no cell,
closure or later iteration holds an earlier event of the same site
that a change in place does not reach. Then a `Ctx` call on a receiver
that must hold this object alone replaces its provenance, as the
redesign allows where the update is strong, and a chain
`l.Info().Ctx(ctx).Msg("")` is silent, while the objects it may alias
keep the weak write. Everywhere else the update joins, and what was
there stays: a `Ctx` call on a Phi of two events counts for neither
alone (#431, #438), and an event made in a loop keeps the provenance
of the iteration that was kept. -/
def strongObject (p : Prog) (x : Nat) : Bool :=
  !(objEscapes p x) &&
    (match defBlock p x with
     | some b => !(p.following b).contains b
     | none => false)

/-- Whether a call makes a new object at its own site: a copy, a
handoff, a `Ctx` call that returns a copy, and the functions that build
a value. A chain method of `Event` returns its receiver and makes
nothing, and `Event.Discard` returns nil. -/
def makesObject (e : Entry) : Bool :=
  match e.effect with
  | .copiesSlot | .dropsSlot | .setsSlot false | .emptySlot
  | .fromGlobal | .returnsStored => true
  | _ => false

/-- The instruction that made the event a receiver is, back through
the methods that return their receiver and the `Ctx` calls in place:
the origin of a chain. A receiver read from memory, a Phi, a func
literal's result and a call that makes no object — an unrelated
result, a nil result, a terminator — have no origin here, and their
updates join. -/
def chainOrigin (p : Prog) : Nat → Nat → Option Nat
  | 0, _ => none
  | f + 1, y =>
    match p.ops[y]? with
    | some (.call ei (some r) _) =>
      match catalog[ei]? with
      | some e =>
        if e.effect = .returnsSelf ∨ e.effect = .setsSlot true then
          chainOrigin p f r
        else if makesObject e then some y
        else none
      | none => none
    | some (.call ei none _) =>
      match catalog[ei]? with
      | some e => if makesObject e then some y else none
      | none => none
    | _ => none

/-- The object `o` may have its provenance replaced by an in-place
call on the receiver `r`, when the receiver must hold `o` alone: a site
object the chain of `r` was made at and `strongObject` allows, or an
unknown object, whose origin is one instance for the whole run, as a
store to its cell is strong on itself (`strongStore`). A `Ctx` call on
a parameter event then replaces the `unknown` provenance it started
with, and the terminator after it is silent; the objects it may alias
keep the weak write, so a fresh `Ctx` call through one parameter joins
`fresh` into the other, whose strong update had made it silent, and
the terminator on the other reports again. In `Prog` a parameter event
is `Op.unknown`, the unknown token, so no receiver holds an unknown
object and this case is the typed domain's, stated here so the Go
domain and this one are the same domain; an unknown origin that
summarizes many instances needs the site conditions, as in
`strongStore`. -/
def strongProvObject (p : Prog) (r : Nat) : AObj → Prop
  | .site y => chainOrigin p p.ops.length r = some y ∧ strongObject p y = true
  | .unknown _ _ => True

/-! ## What a zerolog call does to a provenance set

The transfer of a call is `Entry.effect`, read forwards. A handoff makes
an event or Logger object whose state is the state of what it is made
from; a chain call of `Logger` or `Context` makes a copy in the state
of its receiver; `Logger.Output` keeps `stored` and drops the rest to
`none`, as `Keeps` says; `Event.Ctx` writes every object its receiver
may hold, and every object those may alias, joined but where the
update is strong, which is the in-place call with no separate walk:
another variable holding the same object sees the write, because it
holds the same token (#448), and a variable holding an object that may
be the same sees the weak write, because it may alias it;
`Event.Discard` joins `disabled` the same way and returns nil, so a
Phi of an event and a `Discard` result holds both facts at once
(#442). -/

/-- The state of a copy that drops the context slot, `Logger.Output`:
`stored` is kept, by the analyzer's policy; `disabled` is kept, as the
object still logs nothing; `unknown` may have been stored or not, so it
becomes both; everything else becomes `none`. -/
def dropProvs (ps : ProvSet) : ProvSet := fun q =>
  (q = .stored ∧ (ps .stored ∨ ps .unknown)) ∨
  (q = .none ∧ (ps .none ∨ ps .event ∨ ps .context ∨ ps .fresh ∨ ps .unknown)) ∨
  (q = .disabled ∧ ps .disabled)

/-- The state of the new object a `Ctx` call that returns a copy makes,
`Context.Ctx`: the context slot is set on the copy, so what the receiver
had is superseded, except `stored`, which the policy keeps. A fresh
argument sets `fresh` in place of the source. The receiver's other
provenances do not join in: every concrete object this site makes had
its slot set by this call, which is what a copy is. What joins is the
state the site already had, from another run or iteration, in
`joinProv`. -/
def setCtxProvs (src : Provenance) (ctx : CtxVal) (ps : ProvSet) : ProvSet := fun q =>
  (∃ r, ps r) ∧
    ((q = src ∧ ctx .other) ∨ (q = .fresh ∧ ctx .fresh) ∨
     (q = .stored ∧ ps .stored))

/-- The provenances an in-place `Ctx` call joins into each object its
receiver may hold: the source, when the argument may be another
context, and `fresh`, when it may be fresh. What was there stays,
because the receiver may hold several objects and the call runs on one
of them, because a site in a loop is the event of the latest iteration
and the one kept from an earlier one, and because an object the
receiver's objects may alias is the event the call ran on only when
the two are one. Where the receiver must hold one object whose update
is strong, the transfer replaces that object's provenance instead
(`strongProvObject`, `setCtxProvs`) and joins this into its aliases;
the join here is every other case. -/
def addCtxProvs (src : Provenance) (ctx : CtxVal) : ProvSet := fun q =>
  (q = src ∧ ctx .other) ∨ (q = .fresh ∧ ctx .fresh)

/-- The state a call makes its result object in, from the state of one
object its receiver may hold, by what the body does. For the effects
that make no object, and for a terminator, this is empty and the
transfer below does not use it. -/
def derivedProvs (e : Entry) (ctx : CtxVal) (ps : ProvSet) : ProvSet :=
  match e.effect with
  | .copiesSlot => ps
  | .dropsSlot => dropProvs ps
  | .setsSlot false => setCtxProvs (provOfSource e.recv) ctx ps
  | .emptySlot => ProvSet.single .none
  | .fromGlobal => ProvSet.single .unknown
  | .returnsStored => fun q =>
      (q = .stored ∧ ctx .other) ∨ (q = .fresh ∧ ctx .fresh)
  | _ => ProvSet.empty

/-! ## Transfers

One instruction form at a time. A transfer is a function of the state
before the instruction; the flow equations join the transfers of the
paths that reach a point. Nothing here decides a case by a guard: a
case the domain does not keep is a transfer that joins `unknown`,
stated once. -/

/-- Havoc: what an unseen call may do to what it can reach. The context
state of every reachable object, and of every object it may alias,
joins `unknown`, and every cell of a reachable address's object
and of every object it may alias, at any path, joins the
unknown token, because the call may have written anything there
(#115), through the pointer it was given or through another that
holds the same object, and may keep what it was given and use it
later, so a later write to it is weak, which every write here already
is outside `strongStore`. The may-alias part is not optional: a call
given one parameter may write the object another parameter holds, and
a strong store through the other, read back after the call, must join
the unknown token the call may have left. A reachable unknown token
may be any object or address, so it havocs every provenance and
every cell: `Prog` gives an unknown value no origin or type, where
the Go domain's typed unknown origin may-aliases only its type, and
that precision is the recorded difference of the domains. This is
the choice with the
largest precision cost in the redesign, and the measurement that may
refine it is step 4 of the migration; the sound reading is taken
first. -/
def havoc (p : Prog) (s : AState) : AState :=
  { s with
    cells := fun q t => s.cells q t ∨
      (((∃ c, ReachTok p s (.addr c) ∧
          (q.obj = c.obj ∨ mayAlias p c.obj q.obj = true)) ∨
        ReachTok p s .unknown) ∧ t = .unknown),
    prov := fun o q => s.prov o q ∨
      (((∃ o', ReachTok p s (.obj o') ∧
          (o' = o ∨ mayAlias p o' o = true)) ∨
        ReachTok p s .unknown) ∧ q = .unknown) }

/-- The tokens a load through the address tokens `v` gives: what the
cell of each address token holds, and nothing else. A load does not
join the may-alias cells, nor the summary cells of its own object:
every store that may have written the concrete cell weak-wrote this
abstract cell (`cellCover` in `storeTokens`), a havoc joined the
unknown token into it, an unknown object's cell starts with the
unknown token and a made variable's cells start with nil, so what the
cell holds is already the join over every writer. That is the other
half of the strong update: a store through a parameter replaces its
own cell, and a load through the same parameter reads that cell alone,
without the unknown token the caller left in a may-alias cell. A load
through the unknown token, or through nil, is the unknown token. -/
def loadTokens (s : AState) (v : AVal) : AVal := fun t =>
  (∃ c, v (.addr c) ∧ s.cells c t) ∨
  ((v .unknown ∨ v .nil) ∧ t = .unknown)

open Classical in
/-- A store of the tokens `v` through the address tokens `a`, in two
parts. First the weak write: `v` joins every cell a cell the address
may hold may write (`cellCover`) — the summary cells of its own
object, and the cells of every object it may alias, the same-type
unknown objects and the known allocation sites alike, so a store
through a parameter weak-writes a variable the function made and a
store to that variable weak-writes the parameter's cell. Then, where
`strongStore` names a cell and the address holds that cell's token
alone, the strong update: that one cell holds only `v`, the weak
write into it discarded, and every other cell keeps the join. A store
through a Phi of pointers, a pointer read from memory or a computed
index is the weak write alone, into every cell it may cover. A store
through the unknown token or nil may write any cell, so every cell
joins `v`, and no strong update follows it, the address holding more
than the one token. -/
def storeTokens (p : Prog) (s : AState) (a : Nat) (v : AVal) : AState :=
  let weak : AState :=
    { s with cells := fun q t => s.cells q t ∨
        (∃ c, s.vals a (.addr c) ∧ cellCover p c q ≠ .none ∧ v t) ∨
        ((s.vals a .unknown ∨ s.vals a .nil) ∧ v t) }
  match strongStore p a with
  | some c =>
    { weak with cells := fun q t =>
        if q = c ∧ ∀ t, s.vals a t ↔ t = .addr c then v t
        else weak.cells q t }
  | none => weak

/-- The store the refinement is for, in a program of two pointer
parameters and a variable: a store through the first parameter is
strong on its own cell, which no longer holds what the caller left,
and weak on the second parameter's cell and the variable's, which
keep what they held and join what was stored; and a store to the
variable weak-writes the parameters' cells. -/
example :
    let p : Prog := { ops := [.root false, .root false, .root true],
                      blocks := [] }
    let s : AState := { initialState with
      vals := fun y t =>
        (y = 0 ∧ t = .addr ⟨.unknown 0 (.other 0), []⟩) ∨
        (y = 1 ∧ t = .addr ⟨.unknown 1 (.other 0), []⟩) ∨
        (y = 2 ∧ t = .addr ⟨.site 2, []⟩) }
    let s' := storeTokens p s 0 (fun t => t = .nil)
    (∀ t, s'.cells ⟨.unknown 0 (.other 0), []⟩ t ↔ t = .nil) ∧
    s'.cells ⟨.unknown 1 (.other 0), []⟩ .unknown ∧
    s'.cells ⟨.unknown 1 (.other 0), []⟩ .nil ∧
    s'.cells ⟨.site 2, []⟩ .nil ∧
    (storeTokens p s 2 (fun t => t = .nil)).cells
      ⟨.unknown 0 (.other 0), []⟩ .nil := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [storeTokens, strongStore,
    Prog.place, Prog.placeOf, cellCover, mayAlias, objTy, exactPath,
    initialState, AObj.isUnknown, Place.cover, Place.coverWith,
    captured, addrEscapes, defBlock, Prog.pointOf]

open Classical in
/-- The transfer of a zerolog call: the instruction `x` is a call of the
catalog entry `e` on the receiver `recv`, given a context that `ctx`
says may be fresh or another. The cases are `Entry.effect`:

* A terminator and a direct log call change nothing. A sent event
  keeping its context is the stated hypothesis of the semantics, as the
  oracle assumes it; the verdict is read at the point before the call
  (`silentAt`).
* A method that returns its receiver gives the receiver's tokens,
  nil included. `Event.Ctx` also writes every object the receiver may
  hold, and every object those may alias: joined with the source, or
  with `fresh`, and replaced where the receiver must hold one object
  whose update is strong (`strongProvObject`), which is what makes a
  chain silent, and what makes a terminator on a parameter event
  silent after a `Ctx` call on it in the typed domain. The weak write
  into the aliases is what keeps the strong update sound: a fresh
  `Ctx` call through one parameter joins `fresh` into the other. It
  writes nothing into nil, so a `Ctx` call on a Phi of an event and
  nil updates the event and not the nil (#442); a receiver that may
  hold the unknown token may hold any object, so the weak write
  reaches every object, as a `Discard` and an `UpdateContext` on an
  unknown receiver do below. A call under a
  nil check is the same transfer with the nil token refined away on
  the edge (`refineNil`, #447).
* `Event.Discard` joins `disabled` into its receiver's objects and
  their aliases — replaced, where the update is strong as above —
  and gives nil. The weak `disabled` into an alias can report a
  terminator that in fact logs nothing, when the alias is the
  discarded event; it is kept so every in-place write weak-writes its
  aliases the same way, and the measurement may refine it.
* `Logger.UpdateContext` changes the Logger it runs on in place from a
  `Context` the program does not name, so its objects and their
  aliases join `unknown`.
* A call that makes an object gives the token of its own site, joined
  with nil when the receiver may be nil and the result is an event, as
  `Event.CreateDict` on a nil event is nil, and with the unknown token
  when the receiver may hold a value that is not an object of the
  chain. The site object's state joins what the call derives from each
  object the receiver may hold, and from `unknown` when the receiver
  may hold the unknown token — except a `Ctx` call that returns a
  copy, which sets the slot whatever the receiver held, and the
  functions that build a value, which read no receiver. Making an
  object weak-writes no alias: the object made is a new instance,
  distinct from every object that already exists, and an unknown
  origin that arises later and may be it starts from `unknown`. A
  receiver that holds no token is a point no path reaches, and makes
  nothing: the result holds no token and the site joins no
  provenance.
* A call that touches no context and gives a value of another type
  gives the unknown token when it gives a value of the chain at all,
  and nothing otherwise. Its arguments are not in `Prog`, so what a
  marshaler or a `MsgFunc` argument does is outside the model, as the
  header states.
* A call whose receiver the program does not name, for a method, is
  not a shape `Prog` should give; it gives the unknown token and
  havocs, rather than silence. -/
def callTransfer (p : Prog) (s : AState) (x : Nat) (e : Entry) (recv : Option Nat)
    (ctx : CtxVal) : AState :=
  match recv, e.recv with
  | none, .none =>
    -- A function of zerolog or of `zerolog/log`.
    if makesObject e then
      (({ s with cells := fun c t => s.cells c t ∨
          (c.obj = .site x ∧ t = .nil) } : AState).joinProv
        (.site x) (derivedProvs e ctx ProvSet.empty)).setVal x
        (fun t => t = .obj (.site x))
    else if e.result = .none then s.setVal x (fun _ => False)
    else s.setVal x (fun t => t = .unknown)
  | none, _ => (havoc p s).setVal x (fun t => t = .unknown)
  | some r, _ =>
    let rv : AVal := s.vals r
    match e.effect with
    | .writes | .logsDirectly => s.setVal x (fun _ => False)
    | .returnsSelf => s.setVal x rv
    | .setsSlot true =>
      let s' : AState :=
        { s with prov := fun o q =>
            if strongProvObject p r o ∧ (∀ t, rv t ↔ t = .obj o) then
              setCtxProvs (provOfSource e.recv) ctx (s.prov o) q
            else s.prov o q ∨
              ((rv (.obj o) ∨ rv .unknown ∨
                  ∃ o', rv (.obj o') ∧ mayAlias p o' o = true) ∧
                addCtxProvs (provOfSource e.recv) ctx q) }
      s'.setVal x rv
    | .returnsNil =>
      let s' : AState :=
        { s with prov := fun o q =>
            if strongProvObject p r o ∧ (∀ t, rv t ↔ t = .obj o) then
              q = .disabled ∧ (∃ t, rv t)
            else s.prov o q ∨
              ((rv (.obj o) ∨ rv .unknown ∨
                  ∃ o', rv (.obj o') ∧ mayAlias p o' o = true) ∧
                q = .disabled) }
      s'.setVal x (fun t => (∃ t, rv t) ∧ t = .nil)
    | .updatesInPlace =>
      let s' : AState :=
        { s with prov := fun o q => s.prov o q ∨
            ((rv (.obj o) ∨ rv .unknown ∨
                ∃ o', rv (.obj o') ∧ mayAlias p o' o = true) ∧
              q = .unknown) }
      s'.setVal x (fun _ => False)
    | .unrelated =>
      if e.result = .none then s.setVal x (fun _ => False)
      else s.setVal x (fun t => (∃ t, rv t) ∧ t = .unknown)
    | _ =>
      -- The call makes an object at its own site.
      let derived : ProvSet := fun q =>
        (∃ o, rv (.obj o) ∧ derivedProvs e ctx (s.prov o) q) ∨
        (rv .unknown ∧ derivedProvs e ctx (ProvSet.single .unknown) q) ∨
        ((rv .nil ∨ ∃ c, rv (.addr c)) ∧ e.result ≠ .event ∧ q = .unknown)
      let result : AVal := fun t =>
        ((∃ o, rv (.obj o)) ∨ rv .unknown ∨
          ((rv .nil ∨ ∃ c, rv (.addr c)) ∧ e.result ≠ .event)) ∧
          t = .obj (.site x) ∨
        ((rv .nil ∨ rv .unknown) ∧ e.result = .event ∧ t = .nil) ∨
        ((∃ c, rv (.addr c)) ∧ t = .unknown)
      (({ s with cells := fun c t => s.cells c t ∨
          (c.obj = .site x ∧ t = .nil) } : AState).joinProv
        (.site x) derived).setVal x result

/-- The transfer of one instruction. The forms are `Op`'s:

* `unknown` is a parameter, or the value of a call the analysis cannot
  see: it gives the unknown token, its context value is `other` — a
  parameter context is not fresh — and it havocs what the state can
  reach and its aliases, because an unseen call may write what it was
  given. A parameter at the entry reaches only the unknown objects of
  the pointer parameters, whose cells already hold the unknown token;
  the havoc is the price of `Prog` not telling a parameter from an
  unseen call, and of the unseen call's arguments not being in the
  program.
* `nilConst` gives nil. `root true` makes a variable: its address is
  the derived token of its site, and every cell of the site joins
  nil, the zero value of each field and element, weakly, because the
  summary cells are every instance a loop makes and a closure may
  hold an earlier one. Making the variable weak-writes no may-alias
  cell: the instance is new, distinct from the caller's objects, and
  an unknown origin that arises later and may be it starts from the
  unknown token. The strong update that a reassignment of the
  variable then makes is `strongStore`'s, where it applies.
* `store` and `load` are `storeTokens` and `loadTokens`: a store
  strong on its own cell where `strongStore` allows and weak on every
  may-alias cell, a load of its own cell alone. A load of a context
  value gives `other`: freshness through memory is not kept, which is
  the safe direction for a fresh claim, as a call is taken to replace
  the context only when the argument must be fresh.
* `litCall` gives its argument, and the literal's parameter holds it,
  as `derivedVals` joins over every call.
* `mkClosure` gives the closure object of its site. What the body does
  is the flow equations': entered from its calls, from the returns, or
  from every point, by how it runs, with its writes joined back the
  same way. A closure that is both called and deferred is applied at
  both, each at its own points, and nothing reads it as escaping unless
  it escapes.
* `callFn` and `deferFn` change nothing at their own point; the body's
  writes join at the point after a call, and at the returns and the
  other bodies' entries for a deferred body, in the flow equations.
* A Phi, a func literal's parameter, a pointer parameter and an
  address are not instructions; their values are derived, and a Phi's
  is set on the edge that enters its block. -/
def transfer (p : Prog) (s : AState) (x : Nat) : AState :=
  match p.ops[x]? with
  | some .unknown =>
    ((havoc p s).setVal x (fun t => t = .unknown)).setCtx x
      (fun k => k = .other)
  | some .nilConst => s.setVal x (fun t => t = .nil)
  | some (.call ei recv fresh) =>
    match catalog[ei]? with
    | some e => callTransfer p s x e recv (ctxOfBool fresh)
    | none => (havoc p s).setVal x (fun t => t = .unknown)
  | some (.litCall param arg) =>
    { s.setVal x (s.vals arg) with
      vals := fun y t => if y = param then s.vals arg t
        else (s.setVal x (s.vals arg)).vals y t,
      ctx := fun y k => if y = param then s.ctx arg k else s.ctx y k,
      defs := fun y => s.defs y ∨ y = x ∨ y = param }
  | some (.root true) =>
    (({ s with cells := fun (c : ACell) (t : Token) => s.cells c t ∨
        (c.obj = .site x ∧ t = .nil) } : AState)).setVal x
      (fun t => t = .addr ⟨.site x, []⟩)
  | some (.store a v) =>
    { storeTokens p s a (s.vals v) with
      defs := fun y => s.defs y ∨ y = x }
  | some (.load a) =>
    ((s.setVal x (loadTokens s (s.vals a))).setCtx x
      (fun k => k = .other))
  | some (.mkClosure _) => s.setVal x (fun t => t = .obj (.site x))
  | some _ => { s with defs := fun y => s.defs y ∨ y = x }
  | none => s

/-- Nil refinement on an edge: on the edge where `v != nil` holds, nil
is removed from what `v` may hold; on the edge where `v == nil` holds,
`v` holds only nil. That is #447: under the check, the receiver of a
`Ctx` call in place is the one event, never nil, so the call writes it
and a terminator after it is silent; and `if e == nil { return }` is
the same edge. `Prog` has no branch condition, so the flow equations
below do not apply this — an edge carries the state as it is, which is
sound and less precise — and a program shape that names the condition
of an edge is where it joins the flow. Branches on constants are the
same shape: an edge no run takes carries no state, where the program
says which. Related conditions are not kept; keeping them is a
disjunctive domain, which the redesign leaves a limitation. -/
def refineNil (s : AState) (v : Nat) (isNil : Bool) : AState :=
  { s with vals := fun y t => if y = v then
      (if isNil then t = .nil ∧ s.vals y t else s.vals y t ∧ t ≠ .nil)
      else s.vals y t }

/-! ## The flow equations and the least fixpoint

A program point is a block and a place in it: `(b, i)` is before the
`i`th instruction of block `b`, and `(b, blk.instrs.length)` is its
exit. The state at a point is the join over the paths that reach it, so
a condition on a path is kept only where an edge refines the state,
which `Prog` cannot yet say (`refineNil`). A loop is not a special
case: the state at the header is the join of the entry edge and the
back edge, iterated by the fixpoint. -/

/-- A program point: a block, and a place in it. -/
abbrev Point := Nat × Nat

/-- The instructions of a block, or none for a block there is not. -/
def instrsOf (p : Prog) (b : Nat) : List Nat :=
  ((p.blocks[b]?).map (·.instrs)).getD []

/-- The exit point of a block. -/
def exitPoint (p : Prog) (b : Nat) : Point := (b, (instrsOf p b).length)

/-- Every point of the program. -/
def allPoints (p : Prog) : List Point :=
  (List.range p.blocks.length).flatMap fun b =>
    (List.range ((instrsOf p b).length + 1)).map fun i => (b, i)

/-- The state `s` at the exit of block `q`, carried along the edge into
block `b`: each Phi of `b` holds the value of the edge that `q` is, in
the order of `b`'s predecessors, replacing what it held, and is defined
when that edge is. The join over the predecessors is where a Phi holds
the join of its edges. -/
def enterBlock (p : Prog) (q b : Nat) (s : AState) : AState :=
  match p.blocks[b]? with
  | none => AState.bot
  | some blk =>
    let edgeOf : Nat → Option Nat := fun φ =>
      match p.ops[φ]? with
      | some (.phi edges) => edges[blk.preds.idxOf q]?
      | _ => none
    { s with
      vals := fun y t => if y ∈ blk.phis then
          (match edgeOf y with | some c => s.vals c t | none => False)
          else s.vals y t,
      ctx := fun y k => if y ∈ blk.phis then
          (match edgeOf y with | some c => s.ctx c k | none => False)
          else s.ctx y k,
      defs := fun y => if y ∈ blk.phis then
          (match edgeOf y with | some c => s.defs c | none => False)
          else s.defs y }

/-- The blocks of the body of the closure that starts at `e`: the blocks
it leads to that are in a closure. A nested closure's body is among
them when its entry is led to, and its own entry equations apply too. -/
def bodyBlocks (p : Prog) (e : Nat) : List Nat :=
  (p.blocksAfter e).filter (p.cloOf ·)

/-- The join of the exit states of a list of blocks. -/
def exitsJoin (p : Prog) (X : Point → AState) (bs : List Nat) : AState :=
  AState.joinList (bs.map fun b => X (exitPoint p b))

/-- The closure entries a program makes, calls or defers. -/
def closureEntries (p : Prog) : List Nat :=
  p.ops.filterMap fun
    | .mkClosure e => some e
    | .callFn e => some e
    | .deferFn e => some e
    | _ => none

/-- The Phis of a block, or none for a block there is not. -/
def phisOf (p : Prog) (b : Nat) : List Nat :=
  ((p.blocks[b]?).map (·.phis)).getD []

/-- The ids an instruction reads. A func literal's parameter is not
read by its call: the call passes its argument for it. -/
def operandsOf (p : Prog) (x : Nat) : List Nat :=
  match p.ops[x]? with
  | some (.call _ (some r) _) => [r]
  | some (.phi edges) => edges
  | some (.litCall _ arg) => [arg]
  | some (.fieldAddr b _) => [b]
  | some (.indexAddr b _) => [b]
  | some (.store a v) => [a, v]
  | some (.load a) => [a]
  | _ => []

/-- An id whose value is derived, not defined by an instruction of a
region: a root, a func literal's parameter, or an address naming a
place. -/
def isDerivedOp (p : Prog) (y : Nat) : Prop :=
  match p.ops[y]? with
  | some (.root _) => True
  | some (Op.litParam _) => True
  | some (.fieldAddr _ _) => True
  | some (.indexAddr _ _) => True
  | _ => False

/-- Two blocks are in one region: both in the function, or both in the
body of one closure the program makes, calls or defers. -/
def regionSame (p : Prog) (b b' : Nat) : Prop :=
  (p.cloOf b = false ∧ p.cloOf b' = false) ∨
    ∃ e ∈ closureEntries p, b ∈ bodyBlocks p e ∧ b' ∈ bodyBlocks p e

/-- An operand of a block may be read there: it is derived, or it is
defined by an instruction or a Phi of the block's region. A closure
body therefore reads a captured variable only through its root, by a
load, as go/ssa gives it the variable's address; it does not read a
value the function defined, whose snapshot the entry join of the
calls does not carry. -/
def operandOK (p : Prog) (b y : Nat) : Prop :=
  isDerivedOp p y ∨
    ∃ b', regionSame p b b' ∧ (y ∈ instrsOf p b' ∨ y ∈ phisOf p b')

/-- The root `r` is captured by the closure whose body starts at
`e`: its body loads or stores through an address of `r`. Those roots
are the closure's free variables, as go/ssa gives them; nothing else
of the environment where it is made is in its snapshot. -/
def capturedBy (p : Prog) (e r : Nat) : Bool :=
  (bodyBlocks p e).any fun b =>
    (instrsOf p b).any fun x =>
      match p.ops[x]? with
      | some (.load a) => (p.place a).any (·.root == r)
      | some (.store a _) => (p.place a).any (·.root == r)
      | _ => false

/-- The points at which an instruction of the given form stands. -/
def pointsOf (p : Prog) (f : Op → Bool) : List Point :=
  (allPoints p).filter fun pt =>
    match (instrsOf p pt.1)[pt.2]? with
    | some x => (p.ops[x]?).any f
    | none => false

/-- The state a closure body is entered with, at its entry block `e`,
by how it runs:

* Called where it is made, or through a variable: the join of the
  states at its calls. Its writes join at the point after each call
  (`flow` below), which is applying its summary there. The entry state
  is the join over every call, so the summary is context-insensitive:
  a literal called with a plain event in one place and a contextual
  one in another may report at the second, a precision cost the
  redesign measures, not a hole. Recursion and a literal that calls
  another are the same equations over the call graph, and a return
  value is an abstract value like any other — in `Prog`, the parameter
  a literal returns, joined over its calls in `derivedVals`.
* Deferred: the join of the exits of the blocks of the function that
  return, which is where a deferred body runs, and of the exits of
  every closure body, since a body deferred later runs first and may
  write what this one reads. Its writes join the same way, so a
  deferred terminator is checked in the state at the returns after the
  `defer`, not where it is deferred. A panic that runs it earlier is
  the named hypothesis of the header; applying the summary at every
  point after the `defer` where a call may panic is the choice the
  measurements decide.
* Started with `go`, stored or passed on: interference. The body is
  entered with the join of every point of the program, and its writes
  join at every point (`flow`), so from where it is made to the end of
  the function — and, over-approximately, before it — the cells it
  writes and the objects it may change hold the join of the state and
  its writes, and its terminators are checked against that joined
  state. A deferred closure that captures a variable declared in a
  loop captures the cell of that iteration; cells are per allocation
  site, so the body reads the joined cell, which is sound.

A closure both called and deferred is entered both ways, each at its
own points. A body's writes are joined back into the state at the
call or the return, not replaced into it: the body transfer already
weak-wrote the may-alias cells and objects, and the join carries
those writes. A summary application that replaces a must-write cell
in the Go domain is the same domain only when it weak-writes the
may-alias cells too, as the header's hypothesis states. -/
def closureEntryState (p : Prog) (X : Point → AState) (e : Nat) : AState :=
  let called : AState := AState.joinList
    ((pointsOf p fun op => op == .callFn e).map X)
  let deferred : AState :=
    if (pointsOf p fun op => op == .deferFn e).isEmpty then AState.bot
    else (exitsJoin p X
      ((List.range p.blocks.length).filter fun b =>
        !(p.cloOf b) && (p.succsOf b).isEmpty)).join
      (exitsJoin p X ((closureEntries p).flatMap (bodyBlocks p)))
  let escaping : AState :=
    if p.escaping e then AState.joinList ((allPoints p).map X)
    else AState.bot
  (called.join deferred).join escaping

/-- The writes of the escaping closure bodies, joined at every point:
interference, as `closureEntryState` describes. -/
def escapingWrites (p : Prog) (X : Point → AState) : AState :=
  exitsJoin p X
    (((closureEntries p).filter (p.escaping ·)).flatMap (bodyBlocks p))

/-- One round of the flow equations: the state at a point that the
states `X` at the other points give it. The contributions are the
derived values of the ids that are not instructions; the initial state
at the entry; the transfer of the instruction before the point, with
the writes of a called closure's body joined after its call; the edges
from the predecessors into a block, with a closure body entered as
`closureEntryState` says; and the writes of the escaping bodies, at
every point. -/
def flow (p : Prog) (X : Point → AState) (pt : Point) : AState :=
  let derived : AState := derivedState p (X pt)
  let initial : AState := if pt = (0, 0) then initialState else AState.bot
  let sequential : AState :=
    match pt with
    | (_, 0) => AState.bot
    | (b, i + 1) =>
      match (instrsOf p b)[i]? with
      | some x =>
        let after : AState := transfer p (X (b, i)) x
        match p.ops[x]? with
        | some (.callFn e) => after.join (exitsJoin p X (bodyBlocks p e))
        | _ => after
      | none => AState.bot
  let entry : AState :=
    match pt with
    | (b, 0) =>
      let edges : AState := AState.joinList
        ((((p.blocks[b]?).map (·.preds)).getD []).map fun q =>
          enterBlock p q b (X (exitPoint p q)))
      if (closureEntries p).contains b then
        edges.join (closureEntryState p X b)
      else edges
    | _ => AState.bot
  (((derived.join initial).join sequential).join entry).join
    (escapingWrites p X)

/-- `X` is a pre-fixpoint of the flow equations: one more round gives
nothing the states do not already hold. -/
def PreFix (p : Prog) (X : Point → AState) : Prop :=
  ∀ pt, (flow p X pt).le (X pt)

/-- The abstract state at each program point: the least fixpoint of the
flow equations, as the intersection of their pre-fixpoints. It is a
definition, not a computation; that iterating the equations from the
bottom state reaches it in finitely many rounds — finitely many sites,
unknown origins, cells, tokens and provenances, and monotone
transfers — is the
prototype's worklist, and the proof's Park induction: a state the
equations do not grow, that a run's abstraction is below, is above the
least fixpoint. -/
def abstractStates (p : Prog) (pt : Point) : AState :=
  AState.inf (fun s => ∃ X, PreFix p X ∧ s = X pt)

/-- The SSA shape the exporter gives and the proof rests on, beyond
`Prog.wf`: every operand is read in the region that defines it or is
derived (`operandOK`); an id is defined in one region; a closure is
made, called and deferred in the function, not in a body; every
closure block is in the body of a closure the program makes, calls
or defers; and a func literal's parameter is passed values of the
function. The Go side must keep each of these: they are what
`lean_export_test.go` gives today — a closure called or deferred
only where its `MakeClosure` is the callee, a captured variable read
by a load through its root, no func literal called in a closure
body, and no nested closure — and a shape
that breaks one is refused there or needs its own entry equations.
An instruction and a Phi each stand at one point, as go/ssa gives
each instruction once: a strong update at a site listed twice could
replace the provenance of an instance the first listing made and a
holder still holds, with no cycle back to the first listing for
`strongObject` to see. An edge stays in its region, and a block is
in one closure body: two bodies sharing a block would let a value
one body made be read in the other under the first body's tokens.
A predecessor is an edge too: the flow joins the state at a
predecessor's exit into a block, so a predecessor in another region
would carry that region's tokens into a closure body the entry
equations do not join, and a holder in the caller could gain a
token no entry state holds. go/ssa gives `Preds` as the inverse of
`Succs`, which is what the exporter copies. A Phi's edge operand is
defined at its predecessor's exit in the abstract state: go/ssa
gives the operand defined in the predecessor's region dominating
it, and the exporter copies the edges in predecessor order, so the
may-definedness the flow joins along the paths to that exit holds
it. Without it a frame value a Phi redefines could persist in
tokens whose definedness no entry state records. -/
def Shape (p : Prog) : Prop :=
  (∀ b x, x ∈ instrsOf p b → ∀ y ∈ operandsOf p x, operandOK p b y) ∧
  (∀ b x, x ∈ phisOf p b → ∀ y ∈ operandsOf p x, operandOK p b y) ∧
  (∀ b b' x, (x ∈ instrsOf p b ∨ x ∈ phisOf p b) →
    (x ∈ instrsOf p b' ∨ x ∈ phisOf p b') → regionSame p b b') ∧
  (∀ b x e, x ∈ instrsOf p b →
    (p.ops[x]? = some (.mkClosure e) ∨ p.ops[x]? = some (.callFn e) ∨
      p.ops[x]? = some (.deferFn e)) → p.cloOf b = false) ∧
  (∀ b, p.cloOf b = true → ∃ e ∈ closureEntries p, b ∈ bodyBlocks p e) ∧
  (∀ (param : Nat) (args : List Nat), p.ops[param]? = some (Op.litParam args) →
    ∀ a ∈ args, operandOK p 0 a) ∧
  (∀ b x, p.cloOf b = true → x ∈ instrsOf p b →
    (∀ param arg, p.ops[x]? ≠ some (.litCall param arg)) ∧
    ∀ y ∈ operandsOf p x, ∀ args, p.ops[y]? ≠ some (Op.litParam args)) ∧
  (∀ b (i : Nat) b' (i' : Nat) x, (instrsOf p b)[i]? = some x →
    (instrsOf p b')[i']? = some x → b = b' ∧ i = i') ∧
  (∀ b b' x, x ∈ phisOf p b → x ∈ phisOf p b' → b = b') ∧
  (∀ b blk t, p.blocks[b]? = some blk → t ∈ blk.succs →
    regionSame p b t) ∧
  (∀ b e e', e ∈ closureEntries p → e' ∈ closureEntries p →
    b ∈ bodyBlocks p e → b ∈ bodyBlocks p e' → e = e') ∧
  (∀ b blk q, p.blocks[b]? = some blk → q ∈ blk.preds →
    regionSame p q b) ∧
  (∀ (b q v : Nat) (blk : Block) (edges : List Nat),
    p.blocks[b]? = some blk → q ∈ blk.preds →
    v ∈ blk.phis → p.ops[v]? = some (.phi edges) →
    ∃ c, edges[blk.preds.idxOf q]? = some c ∧
      (abstractStates p (exitPoint p q)).defs c)


/-! ## The verdict at a terminator -/

/-- A token is silent when it is nil, or an object that must have
context, or an object whose state is `disabled` alone. The unknown
token and an address are not silent. -/
def TokenSilent (s : AState) : Token → Prop
  | .nil => True
  | .obj o => MustContext (s.prov o) ∨ DisabledAlone (s.prov o)
  | .addr _ => False
  | .unknown => False

/-- A terminator on the receiver `r` is silent in the state `s` when
every token its receiver may hold is silent. That is the whole
verdict: no merge algebra, no neutral, no memo of traces in progress.
A receiver that may hold no token is a point no path reaches, and is
silent; a run that reaches it with a defined receiver is what the
soundness statement is about, and the invariant of the proof is that
such a run's token is among them. Direct logging is the same on the
Logger. -/
def Silent (s : AState) (r : Nat) : Prop :=
  ∀ t, s.vals r t → TokenSilent s t

/-- The terminator or direct log call at a point is silent: the state
the least fixpoint gives the point, read on its receiver. A call with
no receiver the program names — a direct log call of the global Logger
— is not silent, as the global Logger's context is not known. -/
def silentAt (p : Prog) (b i r : Nat) : Prop :=
  Silent (abstractStates p (b, i)) r

theorem silent_unknown (s : AState) (r : Nat) (h : s.vals r .unknown) :
    ¬ Silent s r :=
  fun hs => hs .unknown h

theorem silent_nil (s : AState) (r : Nat)
    (h : ∀ t, s.vals r t → t = .nil) : Silent s r :=
  fun t ht => by rw [h t ht]; trivial

/-- A must-context state is silent, and a state that joins `fresh` or
`unknown` with a source is not must-context: the join is what reports
a fresh `Ctx` call that can run on the event, whichever Phi the
receiver came through (#431, #438). -/
example : MustContext (ProvSet.single .event) :=
  ⟨Or.inl rfl, by simp [ProvSet.single], by simp [ProvSet.single],
   by simp [ProvSet.single], by simp [ProvSet.single]⟩

example : ¬ MustContext ((ProvSet.single .event).union (ProvSet.single .fresh)) :=
  fun h => h.2.2.1 (Or.inr rfl)

example : DisabledAlone (ProvSet.single .disabled) :=
  ⟨rfl, by simp [ProvSet.single], by simp [ProvSet.single],
   by simp [ProvSet.single], by simp [ProvSet.single],
   by simp [ProvSet.single], by simp [ProvSet.single]⟩

/-! ## A concrete semantics that can alias

The ground the soundness statement is stated on. A run keeps the value
of each instruction, the context state of each object, and what each
cell holds. Identity is explicit: two variables holding one event hold
one object, a `Ctx` call in place changes that object, and a terminator
logs the state of the object its receiver is, not a snapshot of its
chain. Two pointer parameters may hold the address of one instance, so
a store through one is read through the other. A call the analysis
cannot see may write any cell and change any object, and give any
value. A closure value captures the environment it was made in — the
addresses of the variables it captures, so a variable declared in a
loop is the instance of the iteration that made the closure — and its
body may store, call a closure, defer one and make one, which is the
nested closure `Prog.wfClo` refuses and the statement does not claim.
A deferred body runs at a return; a panic running it earlier is not a
step, which is the named hypothesis of the header. -/

/-- The context state of a concrete object: the sources that gave it
the context, whether its context slot holds a fresh context, and
whether it is disabled and logs nothing. A Logger has the first two; an
event has all three. -/
structure CProv where
  src : Sources
  fresh : Bool
  disabled : Bool
  deriving DecidableEq, Repr

/-- What a `Ctx` call leaves in the context slot: a fresh context
replaces the slot, keeping only `stored` by the analyzer's policy, as
`Entry.results` has it; another context sets the source of the call
and is not fresh. Disabled is kept: a disabled event given a context
still logs nothing. -/
def setCtxCProv (src : Sources) (fresh : Bool) (pr : CProv) : CProv :=
  if fresh then { pr with src := Sources.inter pr.src Entry.Policy.stored, fresh := true }
  else { pr with src := Sources.union pr.src src, fresh := false }

/-- What `Logger.Output` leaves: a new Logger without the context slot,
keeping `stored` by policy. -/
def dropCProv (pr : CProv) : CProv :=
  { pr with src := Sources.inter pr.src Entry.Policy.stored, fresh := false }

/-- A concrete value: nil, an object by its identity, the address of a
cell — an instance and the selections from it — a context, fresh or
not, or a closure with the environment it captured. -/
inductive CVal where
  | nil
  | obj (o : Nat)
  | addr (inst : Nat) (path : List CSel)
  | ctx (fresh : Bool)
  | closure (entry : Nat) (env : Nat → CVal) (defs : Nat → Prop)

/-- A concrete cell: an instance, and the selections from it. -/
abbrev CCell := Nat × List CSel

/-- How a closure body was entered, which is where its writes join
the flow at the return: after its call, at every point for an
escaping body, or at a return of the function for a deferred body.
The frame records it so the proof reads the component the return
joins from the run, not from a guess at the return point. -/
inductive FrameOrigin where
  | callFn (e : Nat)
  | esc (e : Nat)
  | pop (e : Nat)
  deriving DecidableEq, Repr

/-- The entry block of the body a frame was entered for. -/
def FrameOrigin.entry : FrameOrigin → Nat
  | .callFn e => e
  | .esc e => e
  | .pop e => e

/-- Where a run goes on when the closure it is in returns: the point,
the block it was entered from, and the environment and definitions of
the frame, which the body's own definitions do not leak into. The heap
and the cells are not restored: what a body writes stays written. -/
structure CFrame where
  blk : Nat
  idx : Nat
  prev : Nat
  env : Nat → CVal
  defs : Nat → Prop
  origin : FrameOrigin

/-- Where a run is: the point, the block it came from, the value and
definedness of each instruction, the context state of each object that
is made, what each written cell holds, the value of each index that is
one value wherever it is met, the frames of the closures it is in, and
the deferred bodies that ran, the latest first, each with the
environment it captured. -/
structure CState where
  blk : Nat
  idx : Nat
  prev : Nat
  env : Nat → CVal
  defs : Nat → Prop
  heap : Nat → Option CProv
  cells : CCell → Option CVal
  iv : Nat → Nat
  frames : List CFrame
  defers : List (Nat × (Nat → CVal) × (Nat → Prop))

/-- The identity `o` is mentioned by a value, through a captured
environment included. -/
inductive Mentions (o : Nat) : CVal → Prop where
  | obj : Mentions o (.obj o)
  | addr (path : List CSel) : Mentions o (.addr o path)
  | closure {e : Nat} {env : Nat → CVal} {defs : Nat → Prop} {v : Nat} :
      Mentions o (env v) → Mentions o (.closure e env defs)

/-- The identity `o` is unused in a run: no object and no cell of it,
and no value, in the environment, in a cell, in a frame or in a
deferred body, mentions it. An allocation takes an unused identity, so
a variable the function makes is a new instance no parameter points to,
and an event a call makes is an event no other value is. -/
def Unused (s : CState) (o : Nat) : Prop :=
  s.heap o = none ∧
  (∀ path, s.cells (o, path) = none) ∧
  (∀ v, ¬ Mentions o (s.env v)) ∧
  (∀ c v, s.cells c = some v → ¬ Mentions o v) ∧
  (∀ f ∈ s.frames, ∀ v, ¬ Mentions o (f.env v)) ∧
  (∀ d ∈ s.defers, ∀ v, ¬ Mentions o (d.2.1 v))

/-- The cell the address `a` names in a run, given the instances and
the index values, and the values of the indexes that may be another on
each run, which a run is given at each use. The root of the address
must be defined: an address of a variable not yet made names nothing a
run may read or write. -/
inductive EvalAddr (p : Prog) (s : CState) : Nat → CCell → Prop where
  | root {r inst : Nat} : p.ops[r]? = some (.root true) ∨
        p.ops[r]? = some (.root false) →
      s.defs r → s.env r = .addr inst [] → EvalAddr p s r (inst, [])
  | fieldAddr {a b k : Nat} {inst : Nat} {path : List CSel} :
      p.ops[a]? = some (.fieldAddr b k) → EvalAddr p s b (inst, path) →
      EvalAddr p s a (inst, path ++ [.f k])
  | indexConst {a b k : Nat} {inst : Nat} {path : List CSel} :
      p.ops[a]? = some (.indexAddr b (.const k)) →
      EvalAddr p s b (inst, path) → EvalAddr p s a (inst, path ++ [.e k])
  | indexOnce {a b j : Nat} {inst : Nat} {path : List CSel} :
      p.ops[a]? = some (.indexAddr b (.once j)) →
      EvalAddr p s b (inst, path) →
      EvalAddr p s a (inst, path ++ [.e (s.iv j)])
  | indexMany {a b k : Nat} {inst : Nat} {path : List CSel} :
      p.ops[a]? = some (.indexAddr b .many) →
      EvalAddr p s b (inst, path) → EvalAddr p s a (inst, path ++ [.e k])

/-- What a zerolog call does in a run, by `Entry.effect`: the heap it
leaves and the value it gives, when it gives one, for the receiver
value `rv` and a context that is fresh when `fresh`. A terminator and
a direct log call leave the heap as it is, which is the hypothesis
that a sent event keeps its context. A method that returns its
receiver gives it. `Event.Ctx` sets the slot of the event it runs on,
in place, and gives it; on a nil event it gives nil. `Event.Discard`
disables the event it runs on and gives nil. A call that makes an
object takes an unused identity and gives it, in the state the effect
derives from the receiver's: a copy or a handoff keeps it, `Output`
drops the slot, a `Ctx` call that returns a copy sets it, a value
built with no context has none, a value from the global Logger has
whatever the global Logger has, and the Logger stored in a context has
`stored`, or nothing when the context is fresh. `Event.CreateDict` on
a nil event is nil. `Logger.UpdateContext` changes the Logger's
fields but not its context, so its source and disabled state stay:
an arbitrary source there would let a receiver the analysis cannot
name — an unrelated call's result, say — strip the context from an
event another holder still holds silently, which no zerolog call
does. A call that touches no context gives
any value of its result type, and no value when it has none. -/
inductive CallEffect (s : CState) (e : Entry) (fresh : Bool) (rv : CVal) :
    (Nat → Option CProv) → Option CVal → Prop where
  | writes : e.effect = .writes → CallEffect s e fresh rv s.heap none
  | logsDirectly : e.effect = .logsDirectly →
      CallEffect s e fresh rv s.heap none
  | returnsSelfObj {o : Nat} : e.effect = .returnsSelf → rv = .obj o →
      CallEffect s e fresh rv s.heap (some (.obj o))
  | returnsSelfNil : e.effect = .returnsSelf → rv = .nil →
      CallEffect s e fresh rv s.heap (some .nil)
  | setsSlotSelfObj {o : Nat} {pr : CProv} : e.effect = .setsSlot true →
      rv = .obj o → s.heap o = some pr →
      CallEffect s e fresh rv
        (fun o' => if o' = o then
          some (setCtxCProv (Entry.Policy.sourceOf e.recv) fresh pr)
          else s.heap o')
        (some (.obj o))
  | setsSlotSelfNil : e.effect = .setsSlot true → rv = .nil →
      CallEffect s e fresh rv s.heap (some .nil)
  | returnsNilObj {o : Nat} {pr : CProv} : e.effect = .returnsNil →
      rv = .obj o → s.heap o = some pr →
      CallEffect s e fresh rv
        (fun o' => if o' = o then some { pr with disabled := true }
          else s.heap o')
        (some .nil)
  | returnsNilNil : e.effect = .returnsNil → rv = .nil →
      CallEffect s e fresh rv s.heap (some .nil)
  | updatesInPlaceObj {o : Nat} {pr pr' : CProv} :
      e.effect = .updatesInPlace → rv = .obj o → s.heap o = some pr →
      pr'.disabled = pr.disabled → pr'.src = pr.src →
      CallEffect s e fresh rv
        (fun o' => if o' = o then some pr' else s.heap o') none
  | copiesObj {o o' : Nat} {pr : CProv} : e.effect = .copiesSlot →
      rv = .obj o → s.heap o = some pr → Unused s o' →
      CallEffect s e fresh rv
        (fun o'' => if o'' = o' then some pr else s.heap o'')
        (some (.obj o'))
  | copiesNil : e.effect = .copiesSlot → rv = .nil → e.result = .event →
      CallEffect s e fresh rv s.heap (some .nil)
  | dropsObj {o o' : Nat} {pr : CProv} : e.effect = .dropsSlot →
      rv = .obj o → s.heap o = some pr → Unused s o' →
      CallEffect s e fresh rv
        (fun o'' => if o'' = o' then some (dropCProv pr) else s.heap o'')
        (some (.obj o'))
  | setsSlotCopyObj {o o' : Nat} {pr : CProv} :
      e.effect = .setsSlot false → rv = .obj o → s.heap o = some pr →
      Unused s o' →
      CallEffect s e fresh rv
        (fun o'' => if o'' = o' then
          some (setCtxCProv (Entry.Policy.sourceOf e.recv) fresh pr)
          else s.heap o'')
        (some (.obj o'))
  | emptySlot {o' : Nat} : e.effect = .emptySlot → Unused s o' →
      CallEffect s e fresh rv
        (fun o'' => if o'' = o' then
          some ⟨Sources.empty, false, false⟩ else s.heap o'')
        (some (.obj o'))
  | fromGlobal {o' : Nat} {pr : CProv} : e.effect = .fromGlobal →
      Unused s o' →
      CallEffect s e fresh rv
        (fun o'' => if o'' = o' then some pr else s.heap o'')
        (some (.obj o'))
  | returnsStored {o' : Nat} : e.effect = .returnsStored →
      Unused s o' →
      CallEffect s e fresh rv
        (fun o'' => if o'' = o' then
          some (if fresh then ⟨Sources.empty, true, false⟩
            else ⟨Entry.Policy.stored, false, false⟩)
          else s.heap o'')
        (some (.obj o'))
  | unrelatedVal {v : CVal} : e.effect = .unrelated → e.result ≠ .none →
      CallEffect s e fresh rv s.heap (some v)
  | unrelatedNone : e.effect = .unrelated → e.result = .none →
      CallEffect s e fresh rv s.heap none

/-- A value an unseen call in the current frame can reach: a defined
value, what a cell of an instance whose address it holds holds, at
any path of that instance, and what a closure value it holds
captured. A caller's frame local is not reachable unless it is
captured or shared through such a cell, and a deferred snapshot is
reachable only through the closure value that holds it: an unseen
call writes what it can reach, which is the hypothesis the header
states, and a heap or cell it cannot reach it does not change.
Without the restriction the statement is false on a closure body
that redefines the id a frame holds and then calls unseen code,
which the abstract havoc, reading the body's state, cannot spoil
for the frame's object. -/
inductive CReachVal (p : Prog) (s : CState) : CVal → Prop where
  | env {v : Nat} : s.defs v → CReachVal p s (s.env v)
  | cell {inst : Nat} {path path₀ : List CSel} {w : CVal} :
      CReachVal p s (.addr inst path₀) →
      s.cells (inst, path) = some w → CReachVal p s w
  | closureEnv {e : Nat} {env : Nat → CVal} {defs : Nat → Prop}
      {v m : Nat} : CReachVal p s (.closure e env defs) → defs v →
      s.defs m → p.ops[m]? = some (Op.mkClosure e) →
      s.env m = .closure e env defs →
      CReachVal p s (env v)

/-- One step of a run. The instruction forms are `Op`'s, and the end of
a block goes to a successor with its Phis, returns from a closure body
to the frame, or, at a return of the function, runs the latest
deferred body and comes back to the same place for the next. A closure
that escapes may run at any point after it is made, and comes back to
the same point. Which closure a `callFn`, a `deferFn` or an escaping
run enters is one a `mkClosure` of that entry made, held by that
`mkClosure`'s own id: the exporter gives a call or a `defer` only
where the `MakeClosure` is the callee, and refuses a call through a
variable, so a closure value an unseen call, a load or a parameter
fabricates — whose captured environment no transfer joined — is
never entered where its body is checked. Without the condition the
statement is false on that shape, as `proof/INVARIANTS.md` records.
A body made in a loop may still be any iteration's snapshot that
the `mkClosure` id last held, which is more runs than Go gives and
the sound direction for the statement. The snapshot holds only the
roots the body captures (`capturedBy`), as go/ssa gives a closure
the addresses of its free variables and nothing else of the
environment where it is made. -/
inductive CStep (p : Prog) : CState → CState → Prop where
  | unknown {s : CState} {x : Nat} {v : CVal}
      {heap' : Nat → Option CProv} {cells' : CCell → Option CVal} :
      (instrsOf p s.blk)[s.idx]? = some x → p.ops[x]? = some .unknown →
      (∀ o, heap' o ≠ s.heap o → CReachVal p s (.obj o)) →
      (∀ c, cells' c ≠ s.cells c →
        ∃ path₀, CReachVal p s (.addr c.1 path₀)) →
      CStep p s
        ({ s with
           idx := s.idx + 1,
           env := fun y => if y = x then v else s.env y,
           defs := fun y => s.defs y ∨ y = x, heap := heap', cells := cells' })
  | nilConst {s : CState} {x : Nat} :
      (instrsOf p s.blk)[s.idx]? = some x → p.ops[x]? = some .nilConst →
      CStep p s
        ({ s with
           idx := s.idx + 1,
           env := fun y => if y = x then .nil else s.env y,
           defs := fun y => s.defs y ∨ y = x })
  | call {s : CState} {x ei : Nat} {recv : Option Nat} {fresh : Bool}
      {e : Entry} {heap' : Nat → Option CProv} {res : Option CVal} :
      (instrsOf p s.blk)[s.idx]? = some x →
      p.ops[x]? = some (.call ei recv fresh) → catalog[ei]? = some e →
      (match recv with
       | none => e.recv = .none
       | some r => e.recv ≠ .none ∧ s.defs r) →
      CallEffect s e fresh
        (match recv with | none => .nil | some r => s.env r) heap' res →
      CStep p s
        ({ s with
           idx := s.idx + 1,
           env := fun y => if y = x then res.getD (s.env y) else s.env y,
           defs := fun y => (y ≠ x ∧ s.defs y) ∨ (y = x ∧ res.isSome),
           heap := heap' })
  | litCall {s : CState} {x param arg : Nat} :
      (instrsOf p s.blk)[s.idx]? = some x →
      p.ops[x]? = some (.litCall param arg) → s.defs arg →
      CStep p s
        ({ s with
           idx := s.idx + 1,
           env := fun y => if y = x ∨ y = param then s.env arg else s.env y,
           defs := fun y => s.defs y ∨ y = x ∨ y = param })
  | root {s : CState} {x inst : Nat} :
      (instrsOf p s.blk)[s.idx]? = some x →
      p.ops[x]? = some (.root true) → Unused s inst →
      CStep p s
        ({ s with
           idx := s.idx + 1,
           env := fun y => if y = x then .addr inst [] else s.env y,
           defs := fun y => s.defs y ∨ y = x })
  | store {s : CState} {x a v : Nat} {c : CCell} :
      (instrsOf p s.blk)[s.idx]? = some x →
      p.ops[x]? = some (.store a v) → EvalAddr p s a c → s.defs v →
      CStep p s
        ({ s with
           idx := s.idx + 1,
           cells := fun c' => if c' = c then some (s.env v) else s.cells c' })
  | load {s : CState} {x a : Nat} {c : CCell} :
      (instrsOf p s.blk)[s.idx]? = some x →
      p.ops[x]? = some (.load a) → EvalAddr p s a c →
      CStep p s
        ({ s with
           idx := s.idx + 1,
           env := fun y => if y = x then (s.cells c).getD .nil else s.env y,
           defs := fun y => s.defs y ∨ y = x })
  | mkClosure {s : CState} {x e : Nat} :
      (instrsOf p s.blk)[s.idx]? = some x →
      p.ops[x]? = some (.mkClosure e) →
      CStep p s
        ({ s with
           idx := s.idx + 1,
           env := fun y => if y = x then
             .closure e
               (fun v => if capturedBy p e v then s.env v else .nil)
               (fun v => capturedBy p e v = true ∧ s.defs v)
             else s.env y,
           defs := fun y => s.defs y ∨ y = x })
  | callFn {s : CState} {x e m : Nat} {env : Nat → CVal}
      {defs : Nat → Prop} :
      (instrsOf p s.blk)[s.idx]? = some x →
      p.ops[x]? = some (.callFn e) → s.defs m →
      p.ops[m]? = some (.mkClosure e) →
      s.env m = .closure e env defs →
      CStep p s
        ({ s with
           blk := e, idx := 0, prev := s.blk, env, defs,
           frames := ⟨s.blk, s.idx + 1, s.prev, s.env, s.defs, .callFn e⟩ ::
             s.frames })
  | deferFn {s : CState} {x e m : Nat} {env : Nat → CVal}
      {defs : Nat → Prop} :
      (instrsOf p s.blk)[s.idx]? = some x →
      p.ops[x]? = some (.deferFn e) → s.defs m →
      p.ops[m]? = some (.mkClosure e) →
      s.env m = .closure e env defs →
      CStep p s
        ({ s with
           idx := s.idx + 1,
           defers := (e, env, defs) :: s.defers })
  | skip {s : CState} {x : Nat} {op : Op} :
      (instrsOf p s.blk)[s.idx]? = some x → p.ops[x]? = some op →
      (match op with
       | .phi _ | .litParam _ | .root false | .fieldAddr _ _
       | .indexAddr _ _ => True
       | _ => False) →
      CStep p s
        ({ s with
           idx := s.idx + 1 })
  | enter {s : CState} {b : Nat} {blk : Block} :
      (instrsOf p s.blk)[s.idx]? = none → b ∈ p.succsOf s.blk →
      p.blocks[b]? = some blk →
      CStep p s
        ({ s with
           blk := b, idx := 0, prev := s.blk,
           env := fun y => if y ∈ blk.phis then
             (match p.ops[y]? with
              | some (.phi edges) =>
                (edges[blk.preds.idxOf s.blk]?).map s.env |>.getD (s.env y)
              | _ => s.env y)
             else s.env y,
           defs := fun y => if y ∈ blk.phis then
             (match p.ops[y]? with
              | some (.phi edges) =>
                (match edges[blk.preds.idxOf s.blk]? with
             | some c => s.defs c | none => False)
              | _ => False)
             else s.defs y })
  | ret {s : CState} {f : CFrame} {rest : List CFrame} :
      (instrsOf p s.blk)[s.idx]? = none → p.succsOf s.blk = [] →
      s.frames = f :: rest →
      CStep p s
        ({ s with
           blk := f.blk, idx := f.idx, prev := f.prev,
           env := f.env, defs := f.defs, frames := rest })
  | popDefer {s : CState} {e : Nat} {env : Nat → CVal}
      {defs : Nat → Prop} {rest : List (Nat × (Nat → CVal) × (Nat → Prop))} :
      (instrsOf p s.blk)[s.idx]? = none → p.succsOf s.blk = [] →
      s.frames = [] → s.defers = (e, env, defs) :: rest →
      CStep p s
        ({ s with
           blk := e, idx := 0, prev := s.blk, env, defs,
           frames := [⟨s.blk, s.idx, s.prev, s.env, s.defs, .pop e⟩],
           defers := rest })
  | escRun {s : CState} {m e : Nat} {env : Nat → CVal}
      {defs : Nat → Prop} :
      s.defs m → p.ops[m]? = some (.mkClosure e) →
      s.env m = .closure e env defs → p.escaping e = true →
      CStep p s
        ({ s with
           blk := e, idx := 0, prev := s.blk, env, defs,
           frames := ⟨s.blk, s.idx, s.prev, s.env, s.defs, .esc e⟩ ::
             s.frames })

/-- Where a run starts: the entry block, nothing defined but the
pointer parameters, each holding the address of an instance the caller
made — two of them the same instance, when the caller passed one
pointer twice — and the heap and cells as the caller left them. -/
def CInitial (p : Prog) (s : CState) : Prop :=
  s.blk = 0 ∧ s.idx = 0 ∧ s.prev = 0 ∧ s.frames = [] ∧ s.defers = [] ∧
  (∀ r, p.ops[r]? = some (.root false) →
    s.defs r ∧ ∃ inst, s.env r = .addr inst []) ∧
  (∀ v, s.defs v → p.ops[v]? = some (.root false))

/-- Every state a run of `p` can be in. -/
inductive CReach (p : Prog) : CState → Prop where
  | init {s : CState} : CInitial p s → CReach p s
  | step {s t : CState} : CReach p s → CStep p s t → CReach p t

/-- What a terminator on the receiver `r` logs is fine: the receiver is
nil, which logs nothing, or the object it is is disabled, which logs
nothing, or it carries the context from one of the sources. A fresh
context alone is not fine, and neither is no source. -/
def LoggedFine (s : CState) (r : Nat) : Prop :=
  s.env r = .nil ∨
  ∃ o pr, s.env r = .obj o ∧ s.heap o = some pr ∧
    (pr.disabled = true ∨ Sources.meets Sources.all pr.src = true)

/-! ## The soundness statement

In the words of the redesign: for every program, every run of it, and
every terminator the run reaches, if the abstract state at that
terminator is silent — every token its receiver may hold is nil,
`disabled` alone, or an object whose provenance set is within
`{event, context, stored}` — then the event the run logs is nil,
disabled, or carries the context. Direct logging is the same on the
Logger. The hypotheses are `Prog.wf`, the shape the exporter gives,
and the ones in the header: a deferred call runs at a return, a sent
event keeps its context, the `fresh` flag of a call is accurate, and
`Entry.effect` is what a zerolog call does to the context; and, for
the unknown object per origin, that `mayAlias` over-approximates
concrete aliasing, that an unknown origin is one instance for the
whole run, and that every write weak-writes its aliases or havocs
what it can reach. Each keeps its counterexample shape in the
redesign or in `proof/INVARIANTS.md`, so what it costs stays stated.
There is no further hypothesis for a strong update: `strongStore` and
`strongProvObject` are the predicates, stated once, and the proof
owes that an update they allow writes the one cell or object, the
may-alias cells and objects keeping the weak write. There is none for
the havoc at an unseen call or the context-insensitive summary: those
are transfers and flow equations above, and their precision is what
the prototype measures.

This is a definition, not a theorem. The proof — a concretization
relation between a run state and an abstract state, preserved by each
transfer, by the join, and by the fixpoint — is step 5 of the
migration, and until it lands nothing may use this as a fact. -/

/-- The receiver type discipline: a terminator's or direct log
call's receiver, where a run reaches it defined, is nil or an
object, never a closure, an address or a context. The Go side must
keep it: the receiver's SSA type is `*Event` or `Logger`, so a value
of that type is nil or an object, and the fabrication in `CStep` —
an `unknown` value, an unrelated call's result, a load of what the
caller left — is read as typed by the id or cell it fills. Without
it a closure stored and loaded back could be a silent receiver
whose object the flow calls must-context, and log nothing fine. -/
def ReceiverTyped (p : Prog) : Prop :=
  ∀ s, CReach p s → ∀ x ei r fresh e,
    (instrsOf p s.blk)[s.idx]? = some x →
    p.ops[x]? = some (.call ei (some r) fresh) →
    catalog[ei]? = some e →
    (e.effect = .writes ∨ e.effect = .logsDirectly) →
    s.defs r →
    s.env r = .nil ∨ ∃ o, s.env r = .obj o

/-- **Soundness of the abstract domain, stated.** A silent terminator
or direct log call logs an event that is nil, disabled, or carries the
context, on every run that reaches it with a defined receiver, in a
program of the exporter's shape (`Shape`) whose receivers keep the
type discipline (`ReceiverTyped`). -/
def Soundness : Prop :=
  ∀ (p : Prog), p.wf = true → Shape p → ReceiverTyped p →
    ∀ s, CReach p s →
    ∀ x ei r fresh e,
      (instrsOf p s.blk)[s.idx]? = some x →
      p.ops[x]? = some (.call ei (some r) fresh) →
      catalog[ei]? = some e →
      (e.effect = .writes ∨ e.effect = .logsDirectly) →
      s.defs r →
      silentAt p s.blk s.idx r →
      LoggedFine s r

end Abstract

end ZerologLintCtx
