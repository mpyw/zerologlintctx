import ZerologLintCtx.Api

/-!
# Trace state

`internal/chain/tracing.go` `traceState`: what a value is traced as. See
`docs/ARCHITECTURE.md` "Trace State". `receiverState` and `setsCtx` are
tested against the Go code on every state and every method.
-/

namespace ZerologLintCtx

/-- `traceState`, `tracing.go:24-33`: the zerolog type the value traced is,
and the sources of context that still count for it. -/
structure TraceState where
  typ : ZType
  accepts : Sources
  deriving DecidableEq, Repr

namespace TraceState

/-- `traceEvent`, `tracing.go:37`: the event of a terminator. -/
def event : TraceState := ⟨.event, Sources.all⟩

/-- `traceLogger`: the Logger of a direct logging call. -/
def logger : TraceState := ⟨.logger, Sources.all⟩

/-- `setsCtx`, `tracing.go:44-46`: a call of `m` gives the value its
context. A source that `st` does not accept is a method like any other. -/
def setsCtx (st : TraceState) (m : Method) : Bool :=
  m.kind == .source && Sources.meets st.accepts m.source

/-- `receiverState`, `tracing.go:66-80`: the state to trace the receiver of a
call of `m` in, when the value `st` traces is made from that receiver. A call
that returns `nil` makes nothing from it. -/
def receiverState (st : TraceState) (m : Method) : Option TraceState :=
  if m.kind == .nil then none
  else if m.recv == st.typ then
    some { st with accepts := if m.kind == .chain then Sources.inter st.accepts m.keeps else st.accepts }
  else if m.kind == .handoff &&
      (m.result == st.typ || (st.typ == .event && m.result == .logger)) then
    some ⟨m.recv, st.accepts⟩
  else
    none

end TraceState

end ZerologLintCtx
