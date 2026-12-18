import ZerologLintCtx.Api

/-!
# What zerolog does with the context of a chain

A port of zerolog v1.35.1, read from its source in the module cache
(`github.com/rs/zerolog@v1.35.1`), and not from `internal/zerologapi`. Each
entry names the declaration it was read from as `file:line`, and says what
the body does with the one thing the analyzer follows: the `ctx` field that
`Event.Ctx` and `Context.Ctx` set, and that `Logger.newEvent` copies into
each event it makes (`log.go:488-503`).

`Entry.expected` is what `zerologapi.Classify` must answer for the entry.
It reads the effect, not the signature, so it is not what `Classify` does
(which reads the signature, and a row of exceptions for what the signature
does not say). `internal/zerologapi/lean_test.go` compares the two on every
function and method of the packages `zerolog` and `zerolog/log`, loaded from
the module cache, and checks every `file:line` below against it.

Where `expected` rests on the analyzer's own decision and not on what
zerolog does, the definition says so (`Entry.expected`, `Policy`).
-/

namespace ZerologLintCtx

/-- The package an entry is declared in. -/
inductive Pkg where
  | zerolog
  | log
  deriving DecidableEq, Repr

/-- What a body does with the context of what it is called on, as zerolog's
source says. -/
inductive Effect where
  /-- Writes the event and ends the chain: `if e == nil { return }`, then
  `e.msg(...)` (`event.go:115`, `:150-170`), which writes `e.buf` to `e.w`
  (`event.go:81-96`). -/
  | writes
  /-- Makes an event from the `Logger` and writes it itself:
  `l.Debug()...Msg(...)` (`log.go:454-483`). -/
  | logsDirectly
  /-- Returns the receiver, `return e`, with its `ctx` as it was. Every
  method of `Event` that adds a field ends so (`event.go:315`, and the
  methods that call another one, as `StrsV` does `e.Strs`). -/
  | returnsSelf
  /-- Returns a value made from the receiver with its `ctx` copied: `return c`
  for a `Context`, a changed copy of the `Logger`, or a new `Event` or
  `Context` that takes `ctx` from the receiver. -/
  | copiesSlot
  /-- Stores its argument in `ctx` of what it returns. `returnsSelf` is true
  when that is the receiver itself (`event.go:499-504`), not a copy
  (`context.go:232-235`). -/
  | setsSlot (returnsSelf : Bool)
  /-- Returns a value made from the receiver without its `ctx`:
  `Logger.Output` is `New(w)` with the level, sampler, stack, hooks and
  fields of the receiver (`log.go:263-277`). -/
  | dropsSlot
  /-- Returns the `Logger` stored in a `context.Context`, whose own `ctx` is
  not set from it (`ctx.go:44-51`). -/
  | returnsStored
  /-- Returns a value built with no `ctx`: `New`, `Nop`, `Dict`. -/
  | emptySlot
  /-- Returns a value built from the package's global `Logger`, which the
  chain does not hold (`log/log.go:14`). -/
  | fromGlobal
  /-- Returns `nil`, not the receiver: `Discard` disables the event first
  (`event.go:103-109`). -/
  | returnsNil
  /-- Changes the receiver's fields in place and leaves its `ctx`:
  `l.context = c.l.context` (`log.go:296-309`). -/
  | updatesInPlace
  /-- Touches no `ctx` that the analyzer follows, and returns no value it
  follows: a getter, or a value of another type. -/
  | unrelated
  deriving DecidableEq, Repr

/-- A function or method of zerolog, read from its source. -/
structure Entry where
  pkg : Pkg
  /-- The receiver's type, or `none` for a function. -/
  recv : ZType
  name : String
  /-- Where its declaration is, `file:line` under the package's directory in
  `github.com/rs/zerolog@v1.35.1`. -/
  src : String
  /-- The zerolog type of its only result, or `none` for a result of another
  type, none, or more than one. -/
  result : ZType
  effect : Effect
  deriving DecidableEq, Repr

namespace Entry

/- The analyzer's own decisions, which zerolog's source does not make. -/
namespace Policy

/-- `Context.Ctx` gives a Logger a context (`SourceContext`) and `Event.Ctx`
gives an event one (`SourceEvent`): the source is named by what it is called
on. -/
def sourceOf : ZType → Sources
  | .event => ⟨true, false, false⟩
  | .context => ⟨false, true, false⟩
  | _ => Sources.empty

/-- A Logger from `zerolog.Ctx(ctx)` counts as having context, though zerolog
does not set its `ctx`: the code took it from the context on purpose
(`docs/ARCHITECTURE.md` "Trace State", the note after the table). -/
def stored : Sources := ⟨false, false, true⟩

/-- `Logger.Output` drops `ctx` (`dropsSlot`), but the Logger it returns is
still the one that came out of a context: it keeps only `stored`. -/
def keepsAfterOutput : Sources := stored

end Policy

/-- What `Classify` must answer for the entry. -/
def expected (e : Entry) : Method :=
  let base : Method :=
    { kind := .other, recv := e.recv, result := e.result, keeps := Sources.empty,
      sameAsRecv := false, source := Sources.empty }
  match e.effect with
  | .writes => { base with kind := .terminator }
  | .logsDirectly => { base with kind := .directLog }
  | .returnsSelf => { base with kind := .chain, keeps := Sources.all, sameAsRecv := true }
  | .copiesSlot =>
    { base with kind := if e.result == e.recv then .chain else .handoff, keeps := Sources.all }
  | .setsSlot self =>
    { base with kind := .source, keeps := Sources.all, sameAsRecv := self,
                source := Policy.sourceOf e.recv }
  | .dropsSlot => { base with kind := .chain, keeps := Policy.keepsAfterOutput }
  | .returnsStored => { base with kind := .source, source := Policy.stored }
  | .returnsNil => { base with kind := .nil }
  | .updatesInPlace => { base with kind := .inPlaceUpdate }
  | .emptySlot | .fromGlobal | .unrelated => base

end Entry

/-- A method of `*Event`, in `event.go`. -/
def ev (name : String) (line : Nat) (effect : Effect) (result : ZType := .event) : Entry :=
  { pkg := .zerolog, recv := .event, name, src := s!"event.go:{line}", result, effect }

/-- A method of `Context`, in `context.go`. -/
def cx (name : String) (line : Nat) (effect : Effect) (result : ZType) : Entry :=
  { pkg := .zerolog, recv := .context, name, src := s!"context.go:{line}", result, effect }

/-- A method of `Logger`, in `file`. -/
def lg (name : String) (file : String) (line : Nat) (effect : Effect) (result : ZType) : Entry :=
  { pkg := .zerolog, recv := .logger, name, src := s!"{file}:{line}", result, effect }

/-- A function of `zerolog`. -/
def zf (name : String) (file : String) (line : Nat) (effect : Effect) (result : ZType) : Entry :=
  { pkg := .zerolog, recv := .none, name, src := s!"{file}:{line}", result, effect }

/-- A function of `zerolog/log`, in `log/log.go`. -/
def lf (name : String) (line : Nat) (effect : Effect) (result : ZType) : Entry :=
  { pkg := .log, recv := .none, name, src := s!"log/log.go:{line}", result, effect }

/-- Every method of `*Event`, `Context` and `Logger`, and the functions of
`zerolog` and `zerolog/log` that make or take a value of the chain.

`Event`: every method that adds a field ends in `return e` or in a call of
one that does. The ones that do not are listed below them. `Msg`, `Msgf`,
`MsgFunc` and `Send` write the event. `Ctx` stores `ctx` (`event.go:499`).
`Discard` returns `nil` (`event.go:103`). `CreateDict` is a new event that
takes `e.ctx`, `e.stack` and `e.ch` (`event.go:195-200`). `CreateArray` is an
`*Array`, which `ctx` is copied to and the chain does not follow
(`event.go:216-224`). -/
def eventEntries : List Entry := [
  ev "Enabled" 98 .unrelated .none,
  ev "Discard" 103 .returnsNil,
  ev "Msg" 115 .writes .none,
  ev "Send" 125 .writes .none,
  ev "Msgf" 136 .writes .none,
  ev "MsgFunc" 143 .writes .none,
  ev "Fields" 172 .returnsSelf,
  ev "Dict" 182 .returnsSelf,
  ev "CreateDict" 195 .copiesSlot,
  ev "CreateArray" 216 .unrelated .none,
  ev "Array" 229 .returnsSelf,
  ev "Object" 252 .returnsSelf,
  ev "Objects" 271 .returnsSelf,
  ev "ObjectsV" 290 .returnsSelf,
  ev "Func" 295 .returnsSelf,
  ev "EmbedObject" 303 .returnsSelf,
  ev "Str" 315 .returnsSelf,
  ev "Strs" 326 .returnsSelf,
  ev "StrsV" 337 .returnsSelf,
  ev "Stringer" 344 .returnsSelf,
  ev "Stringers" 357 .returnsSelf,
  ev "StringersV" 371 .returnsSelf,
  ev "Bytes" 379 .returnsSelf,
  ev "Hex" 388 .returnsSelf,
  ev "RawJSON" 400 .returnsSelf,
  ev "RawCBOR" 412 .returnsSelf,
  ev "AnErr" 422 .returnsSelf,
  ev "Errs" 445 .returnsSelf,
  ev "Err" 461 .returnsSelf,
  ev "Stack" 488 .returnsSelf,
  ev "Ctx" 499 (.setsSlot true),
  ev "GetCtx" 510 .unrelated .none,
  ev "Bool" 518 .returnsSelf,
  ev "Bools" 527 .returnsSelf,
  ev "Int" 536 .returnsSelf,
  ev "Ints" 545 .returnsSelf,
  ev "Int8" 554 .returnsSelf,
  ev "Ints8" 563 .returnsSelf,
  ev "Int16" 572 .returnsSelf,
  ev "Ints16" 581 .returnsSelf,
  ev "Int32" 590 .returnsSelf,
  ev "Ints32" 599 .returnsSelf,
  ev "Int64" 608 .returnsSelf,
  ev "Ints64" 617 .returnsSelf,
  ev "Uint" 626 .returnsSelf,
  ev "Uints" 635 .returnsSelf,
  ev "Uint8" 644 .returnsSelf,
  ev "Uints8" 653 .returnsSelf,
  ev "Uint16" 662 .returnsSelf,
  ev "Uints16" 671 .returnsSelf,
  ev "Uint32" 680 .returnsSelf,
  ev "Uints32" 689 .returnsSelf,
  ev "Uint64" 698 .returnsSelf,
  ev "Uints64" 707 .returnsSelf,
  ev "Float32" 716 .returnsSelf,
  ev "Floats32" 725 .returnsSelf,
  ev "Float64" 734 .returnsSelf,
  ev "Floats64" 743 .returnsSelf,
  ev "Timestamp" 756 .returnsSelf,
  ev "Time" 765 .returnsSelf,
  ev "Times" 774 .returnsSelf,
  ev "Dur" 785 .returnsSelf,
  ev "Durs" 796 .returnsSelf,
  ev "TimeDiff" 807 .returnsSelf,
  ev "Any" 820 .returnsSelf,
  ev "Interface" 825 .returnsSelf,
  ev "Type" 837 .returnsSelf,
  ev "CallerSkipFrame" 847 .returnsSelf,
  ev "Caller" 858 .returnsSelf,
  ev "IPAddr" 877 .returnsSelf,
  ev "IPAddrs" 886 .returnsSelf,
  ev "IPPrefix" 895 .returnsSelf,
  ev "IPPrefixes" 904 .returnsSelf,
  ev "MACAddr" 913 .returnsSelf
]

/-- `Context`: every method that adds a field changes `c.l` and ends in
`return c`, a copy (`context.go:111`). `Ctx` stores `ctx` in the copy
(`context.go:232`). `Logger` is `c.l` (`context.go:17`). `CreateDict` is a new
event with `c.l.ctx` (`context.go:41-43`), which `Classify` does not follow
(its limitation, `zerologapi.go:141-145`). `Reset` empties the fields and
keeps `ctx` (`context.go:456-459`). -/
def contextEntries : List Entry := [
  cx "Logger" 17 .copiesSlot .logger,
  cx "Fields" 24 .copiesSlot .context,
  cx "Dict" 30 .copiesSlot .context,
  cx "CreateDict" 41 .copiesSlot .event,
  cx "CreateArray" 49 .unrelated .none,
  cx "Array" 60 .copiesSlot .context,
  cx "Object" 73 .copiesSlot .context,
  cx "Objects" 85 .copiesSlot .context,
  cx "ObjectsV" 97 .copiesSlot .context,
  cx "EmbedObject" 102 .copiesSlot .context,
  cx "Str" 111 .copiesSlot .context,
  cx "Strs" 119 .copiesSlot .context,
  cx "StrsV" 127 .copiesSlot .context,
  cx "Stringer" 132 .copiesSlot .context,
  cx "Stringers" 146 .copiesSlot .context,
  cx "StringersV" 156 .copiesSlot .context,
  cx "Bytes" 161 .copiesSlot .context,
  cx "Hex" 167 .copiesSlot .context,
  cx "RawJSON" 176 .copiesSlot .context,
  cx "AnErr" 183 .copiesSlot .context,
  cx "Errs" 203 .copiesSlot .context,
  cx "Err" 209 .copiesSlot .context,
  cx "Ctx" 232 (.setsSlot false) .context,
  cx "Bool" 238 .copiesSlot .context,
  cx "Bools" 244 .copiesSlot .context,
  cx "Int" 250 .copiesSlot .context,
  cx "Ints" 256 .copiesSlot .context,
  cx "Int8" 262 .copiesSlot .context,
  cx "Ints8" 268 .copiesSlot .context,
  cx "Int16" 274 .copiesSlot .context,
  cx "Ints16" 280 .copiesSlot .context,
  cx "Int32" 286 .copiesSlot .context,
  cx "Ints32" 292 .copiesSlot .context,
  cx "Int64" 298 .copiesSlot .context,
  cx "Ints64" 304 .copiesSlot .context,
  cx "Uint" 310 .copiesSlot .context,
  cx "Uints" 316 .copiesSlot .context,
  cx "Uint8" 322 .copiesSlot .context,
  cx "Uints8" 328 .copiesSlot .context,
  cx "Uint16" 334 .copiesSlot .context,
  cx "Uints16" 340 .copiesSlot .context,
  cx "Uint32" 346 .copiesSlot .context,
  cx "Uints32" 352 .copiesSlot .context,
  cx "Uint64" 358 .copiesSlot .context,
  cx "Uints64" 364 .copiesSlot .context,
  cx "Float32" 370 .copiesSlot .context,
  cx "Floats32" 376 .copiesSlot .context,
  cx "Float64" 382 .copiesSlot .context,
  cx "Floats64" 388 .copiesSlot .context,
  cx "Timestamp" 406 .copiesSlot .context,
  cx "Time" 412 .copiesSlot .context,
  cx "Times" 418 .copiesSlot .context,
  cx "Dur" 424 .copiesSlot .context,
  cx "Durs" 430 .copiesSlot .context,
  cx "Interface" 436 .copiesSlot .context,
  cx "Type" 445 .copiesSlot .context,
  cx "Any" 451 .copiesSlot .context,
  cx "Reset" 456 .copiesSlot .context,
  cx "Caller" 488 .copiesSlot .context,
  cx "CallerWithSkipFrameCount" 496 .copiesSlot .context,
  cx "Stack" 502 .copiesSlot .context,
  cx "IPAddr" 508 .copiesSlot .context,
  cx "IPAddrs" 514 .copiesSlot .context,
  cx "IPPrefix" 520 .copiesSlot .context,
  cx "IPPrefixes" 526 .copiesSlot .context,
  cx "MACAddr" 532 .copiesSlot .context
]

/-- `Logger`: a value receiver changes a copy and returns it, so `ctx` is
kept (`Level`, `Sample`, `Hook`, `log.go:311-336`), except `Output`, which
builds a new Logger and drops it (`log.go:263-277`). `With` is `Context{l}`
(`log.go:279-293`). The level methods make an event with `l.ctx` through
`newEvent` (`log.go:341-452`, `:488-503`). `Print`, `Printf`, `Println` and
`Write` make one and write it (`log.go:454-483`). `UpdateContext` copies back
only `context` (`log.go:296-309`). -/
def loggerEntries : List Entry := [
  lg "WithContext" "ctx.go" 33 .unrelated .none,
  lg "Output" "log.go" 263 .dropsSlot .logger,
  lg "With" "log.go" 279 .copiesSlot .context,
  lg "UpdateContext" "log.go" 296 .updatesInPlace .none,
  lg "Level" "log.go" 311 .copiesSlot .logger,
  lg "GetLevel" "log.go" 317 .unrelated .none,
  lg "Sample" "log.go" 322 .copiesSlot .logger,
  lg "Hook" "log.go" 328 .copiesSlot .logger,
  lg "Trace" "log.go" 341 .copiesSlot .event,
  lg "Debug" "log.go" 348 .copiesSlot .event,
  lg "Info" "log.go" 355 .copiesSlot .event,
  lg "Warn" "log.go" 362 .copiesSlot .event,
  lg "Error" "log.go" 369 .copiesSlot .event,
  lg "Err" "log.go" 377 .copiesSlot .event,
  lg "Fatal" "log.go" 390 .copiesSlot .event,
  lg "Panic" "log.go" 410 .copiesSlot .event,
  lg "WithLevel" "log.go" 419 .copiesSlot .event,
  lg "Log" "log.go" 448 .copiesSlot .event,
  lg "Print" "log.go" 454 .logsDirectly .none,
  lg "Printf" "log.go" 462 .logsDirectly .none,
  lg "Println" "log.go" 470 .logsDirectly .none,
  lg "Write" "log.go" 478 .logsDirectly .none
]

/-- The functions of `zerolog` that make a value of the chain or take a
`context.Context` or a value of the chain. `New` and `Nop` build a Logger with
no `ctx` (`log.go:246-260`), and `Dict` an event with none (`event.go:208-210`).
`Ctx` returns the Logger stored in `ctx` (`ctx.go:44-51`). `NewSlogHandler`
keeps a copy of a Logger in a handler, which is not of the chain
(`slog.go:21-23`). Every other function of the package makes or takes nothing
of the chain. -/
def zerologFunctions : List Entry := [
  zf "Ctx" "ctx.go" 44 .returnsStored .logger,
  zf "Dict" "event.go" 208 .emptySlot .event,
  zf "New" "log.go" 246 .emptySlot .logger,
  zf "Nop" "log.go" 258 .emptySlot .logger,
  zf "NewSlogHandler" "slog.go" 21 .unrelated .none
]

/-- The functions of `zerolog/log`. All but `Ctx` call a method of the global
`Logger` (`log/log.go:14`), whose context is not known, and `Ctx` is
`zerolog.Ctx` (`log/log.go:129-131`). `Print` and `Printf` write an event of
the global Logger (`log/log.go:117-127`). -/
def logFunctions : List Entry := [
  lf "Output" 17 .fromGlobal .logger,
  lf "With" 22 .fromGlobal .context,
  lf "Level" 27 .fromGlobal .logger,
  lf "Sample" 32 .fromGlobal .logger,
  lf "Hook" 37 .fromGlobal .logger,
  lf "Err" 45 .fromGlobal .event,
  lf "Trace" 52 .fromGlobal .event,
  lf "Debug" 59 .fromGlobal .event,
  lf "Info" 66 .fromGlobal .event,
  lf "Warn" 73 .fromGlobal .event,
  lf "Error" 80 .fromGlobal .event,
  lf "Fatal" 88 .fromGlobal .event,
  lf "Panic" 96 .fromGlobal .event,
  lf "WithLevel" 103 .fromGlobal .event,
  lf "Log" 111 .fromGlobal .event,
  lf "Print" 117 .logsDirectly .none,
  lf "Printf" 123 .logsDirectly .none,
  lf "Ctx" 129 .returnsStored .logger
]

/-- Every entry. -/
def catalog : List Entry :=
  eventEntries ++ contextEntries ++ loggerEntries ++ zerologFunctions ++ logFunctions

namespace Entry

/-- What names an entry: the package, the receiver's type, and the name. -/
def key (e : Entry) : Pkg × ZType × String := (e.pkg, e.recv, e.name)

end Entry

theorem catalog_length : catalog.length = 185 := by decide +kernel

theorem catalog_keys_nodup : (catalog.map Entry.key).Nodup := by decide +kernel

/-! ## What the port says of zerolog v1.35.1

Facts about the whole library, which the analyzer's tables are held to (by the
differential test) and the tracer relies on. -/

/-- The calls that end an `Event` chain are the four that write the event. -/
theorem terminators_exact :
    ∀ e ∈ catalog, e.expected.kind = .terminator ↔
      (e.pkg = .zerolog ∧ e.recv = .event ∧ e.name ∈ ["Msg", "Msgf", "MsgFunc", "Send"]) := by
  decide +kernel

/-- The calls that log without an `Event` chain are `Print`, `Printf`,
`Println` and `Write` of a Logger, and `Print` and `Printf` of `zerolog/log`. -/
theorem direct_logs_exact :
    ∀ e ∈ catalog, e.expected.kind = .directLog ↔
      (e.recv = .logger ∨ e.recv = .none) ∧ e.name ∈ ["Print", "Printf", "Println", "Write"] := by
  decide +kernel

/-- The calls that set the context are the four `Ctx`: of an event, of a
Context, and the two that return the Logger stored in a `context.Context`. -/
theorem sources_exact :
    ∀ e ∈ catalog, e.expected.kind = .source ↔
      e.name = "Ctx" ∧ (e.recv = .event ∨ e.recv = .context ∨ e.recv = .none) := by
  decide +kernel

/-- The one call that keeps only some sources is `Logger.Output`. -/
theorem only_output_narrows :
    ∀ e ∈ catalog, e.expected.kind = .chain →
      e.expected.keeps = Sources.all ∨ (e.name = "Output" ∧ e.expected.keeps = Entry.Policy.stored) := by
  decide +kernel

/-- A handoff is made from a Logger or a Context. -/
theorem handoff_shapes :
    ∀ e ∈ catalog, e.expected.kind = .handoff →
      (e.recv = .logger ∧ (e.result = .event ∨ e.result = .context)) ∨
        (e.recv = .context ∧ (e.result = .logger ∨ e.result = .event)) := by
  decide +kernel

/-- The chain method of `Event` that returns an event but not the receiver
itself: `CreateDict` returns a new event. Every other returns the receiver. -/
theorem event_chain_returns_self :
    ∀ e ∈ catalog, e.recv = .event → e.expected.kind = .chain →
      (e.expected.sameAsRecv = true ↔ e.name ≠ "CreateDict") := by
  decide +kernel

/-- The one call that `Classify` must say returns `nil` is `Event.Discard`, and
it is the one that zerolog's source says does (`event.go:103-109`). -/
theorem nil_is_discard :
    ∀ e ∈ catalog, e.expected.kind = .nil ↔ (e.effect = .returnsNil ∧ e.recv = .event ∧ e.name = "Discard") := by
  decide +kernel

end ZerologLintCtx
