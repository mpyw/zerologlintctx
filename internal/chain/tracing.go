package chain

import (
	"go/token"
	"iter"
	"math"
	"slices"

	"golang.org/x/tools/go/ssa"

	"github.com/mpyw/zerologlintctx/internal/ssaflow"
	"github.com/mpyw/zerologlintctx/internal/zerologapi"
)

// =============================================================================
// Trace State
// =============================================================================

// traceState is what a value is traced as: the zerolog type it is, and the
// sources of context that still count for it. Logger.Output drops the
// context that Context.Ctx sets, so past it only a logger stored in a
// context, from zerolog.Ctx(ctx), counts.
//
//declscope:shared // memo.go keys each trace by it
type traceState struct {
	// typ is the zerolog type of the value traced.
	//
	//declscope:private
	typ zerologapi.Type
	// accepts are the sources of context that count for it.
	//
	//declscope:private
	accepts zerologapi.Sources
}

var (
	// traceEvent traces the event of a terminator.
	traceEvent = traceState{typ: zerologapi.TypeEvent, accepts: zerologapi.AllSources}
	// traceLogger traces the Logger of a direct logging call.
	traceLogger = traceState{typ: zerologapi.TypeLogger, accepts: zerologapi.AllSources}
)

// setsCtx reports whether a call of m gives the value st traces its
// context. A source that st does not accept is a method like any other.
func (st traceState) setsCtx(m zerologapi.Method) bool {
	return m.Kind == zerologapi.KindSource && st.accepts&m.Source != 0
}

// receiverState returns the state to trace the receiver of a call of m in,
// when the value st traces is made from that receiver:
//
//   - A method of the type st traces, in the same state. A chain method, such
//     as Event.Str or Logger.Output, keeps only the sources its result keeps.
//   - A handoff whose result is that type, such as Logger.Info for an event,
//     in the state of the receiver's type.
//   - For an event, a handoff whose result is a Logger, which is what an
//     event is made from: Context.Logger, in the state of a Context.
//
// The last one is for a value of another type. The first argument of an
// unknown function is traced in the state of its result, as for a method
// expression read from a map:
//
//	levels[level](&l).Msg("x") // l is traced as an event
//
// A Logger and a Context need no such case: the handoff that makes either
// one is a method of the other, which the first case follows.
func (st traceState) receiverState(m zerologapi.Method) (traceState, bool) {
	switch {
	case m.Kind == zerologapi.KindNil:
		// Nothing is made from the receiver: the result is nil
	case m.Recv == st.typ:
		if m.Kind == zerologapi.KindChain {
			st.accepts &= m.Keeps
		}
		return st, true
	case m.Kind == zerologapi.KindHandoff &&
		(m.Result == st.typ || st.typ == zerologapi.TypeEvent && m.Result == zerologapi.TypeLogger):
		return traceState{typ: m.Recv, accepts: st.accepts}, true
	}
	return traceState{}, false
}

// =============================================================================
// Tracer
// =============================================================================

// tracer follows SSA values backwards to find whether context was set.
//
//declscope:shared // checker.go holds one per package
type tracer struct {
	// memo keeps the verdict of each value traced, per trace state, so that
	// it is not worked out again for the next call that reaches it. Without
	// it, a chain of Phis whose edges all lead to the previous one is traced
	// once per path, 2^n times in all.
	//
	//declscope:private
	memo traceMemo
	// positions finds where each instruction is in its block, for the
	// resolver, which walks back from a read once per trace of it.
	//
	//declscope:private
	positions ssaflow.Positions
	// closures indexes the closures and func literals of the package.
	//
	//declscope:private
	closures *ssaflow.Closures
	// events finds which event each value of a chain is, for a Ctx call in
	// place.
	//
	//declscope:private
	events *eventIndex
	// summaries keeps what each func literal returns, for every call of it.
	//
	//declscope:private
	summaries traceSummaries
}

// newTracer creates a tracer with nothing found yet.
//
//declscope:shared // checker.go creates one per package
func newTracer() *tracer {
	positions, closures := make(ssaflow.Positions), ssaflow.NewClosures()
	return &tracer{
		memo:      newTraceMemo(),
		positions: positions,
		closures:  closures,
		events:    newEventIndex(positions, closures),
		summaries: traceSummaries{done: make(map[traceSummaryKey]*traceSummary), low: math.MaxInt},
	}
}

// loggerHasCtx traces a Logger value, the receiver of the direct logging
// call at, such as Logger.Print, to check if the Logger carries a context.
// Logger.Print builds its event from the Logger, as Logger.Info does, so
// the event takes the Logger's context.
//
//declscope:shared // checker.go asks this of each direct logging call's receiver
func (tr *tracer) loggerHasCtx(v ssa.Value, at ssa.Instruction) bool {
	return tr.traceReceiver(v, at, traceLogger) == yes
}

// traceValue traces an SSA value backwards to find if context was set.
//
// Tracing flow:
//
//	┌─────────────────────────────────────────────────────────────────┐
//	│                    traceValue Decision Tree                      │
//	│                                                                  │
//	│  Input: ssa.Value                                                │
//	│     │                                                            │
//	│     ├─ In progress? → neutral (a cycle adds no source)          │
//	│     ├─ Traced before? → the verdict kept (see traceMemo)        │
//	│     │                                                            │
//	│     ├─ Is *ssa.Call?                                             │
//	│     │     │                                                      │
//	│     │     ├─ No static callee? → trace receiver                 │
//	│     │     │                                                      │
//	│     │     ├─ Func literal? → trace return values                │
//	│     │     │                                                      │
//	│     │     ├─ Returns nil (Event.Discard)? → yes                 │
//	│     │     ├─ Sets context? → yes                                │
//	│     │     ├─ Handoff? → trace receiver in the state of its type │
//	│     │     └─ Receiver of the traced type? → trace receiver      │
//	│     │                                                            │
//	│     ├─ A nil event? → yes (it logs nothing)                     │
//	│     └─ Not a Call → traceCommon (Phi, UnOp, Alloc, etc.)        │
//	└─────────────────────────────────────────────────────────────────┘
func (tr *tracer) traceValue(v ssa.Value, st traceState) verdict {
	return tr.memo.trace(memoKey{v: v, st: st}, true, func() verdict {
		return tr.traceUncached(v, st)
	})
}

// traceUncached does the work of traceValue for a value not traced yet.
func (tr *tracer) traceUncached(v ssa.Value, st traceState) verdict {
	call, ok := v.(*ssa.Call)
	if !ok {
		if ssaflow.IsNilConst(v) && st.typ == zerologapi.TypeEvent {
			return yes // A nil event logs nothing
		}
		return tr.traceCommon(v, st)
	}

	c, declared := tr.calleeOf(&call.Call)
	if !declared {
		if found, ok := tr.traceFuncLiteralResult(call, 0, st); ok {
			return found
		}
		// Dynamic dispatch: the method is not known, and the first argument
		// is taken for its receiver
		recv := ssaflow.CalleeReceiver(&call.Call)
		if recv == nil {
			return no
		}
		return tr.traceReceiver(recv, call, st)
	}

	if c.api.Kind == zerologapi.KindNil && st.typ == zerologapi.TypeEvent {
		return yes // Event.Discard gives a nil event, which logs nothing
	}
	if st.setsCtx(c.api) {
		// A fresh context.Background() or TODO() given in place of the one in
		// scope replaces what the chain had
		return verdictOf(!tr.givesFreshContext(&call.Call))
	}
	if next, ok := st.receiverState(c.api); ok {
		return tr.traceCalleeReceiver(c, call, next)
	}
	return no
}

// calleeOf resolves the callee of a call as calleeOf does, with the
// closures of the package.
//
//declscope:shared // checker.go resolves every call through it
func (tr *tracer) calleeOf(cc *ssa.CallCommon) (callee, bool) {
	return calleeOf(cc, tr.closures)
}

// givesFreshContext reports whether cc, a call of a Ctx of zerolog, gives it
// a fresh context.Background() or TODO() (see isFreshContext). The context is
// the last argument in each form of the call.
func (tr *tracer) givesFreshContext(cc *ssa.CallCommon) bool {
	return len(cc.Args) > 0 && isFreshContext(cc.Args[len(cc.Args)-1], tr.positions, tr.closures)
}

// traceSource traces v, one of the values something can be, such as an edge
// of a Phi or a value stored. A nil event logs nothing, so it is neutral there:
// the nil constant, or the result of a call that returns nil, Event.Discard.
// Read directly, as the receiver of a call, a nil event is yes (see
// traceUncached): neutral would be reported, as a value with no source is.
func (tr *tracer) traceSource(v ssa.Value, st traceState) verdict {
	if ssaflow.IsNilConst(v) || tr.givesNil(v, st) {
		return neutral
	}
	return tr.traceValue(v, st)
}

// givesNil reports whether v, traced in st, is a call of a method that
// returns nil. Only an event can be nil so, and the callee is looked up only
// for one: a Logger updated many times would pay for it on every edge.
func (tr *tracer) givesNil(v ssa.Value, st traceState) bool {
	call, ok := v.(*ssa.Call)
	if !ok || st.typ != zerologapi.TypeEvent {
		return false
	}
	c, declared := tr.calleeOf(&call.Call)
	return declared && c.api.Kind == zerologapi.KindNil
}

// =============================================================================
// Common SSA Value Handling
// =============================================================================

// traceCommon handles common SSA value types (Phi, UnOp, FreeVar, etc.).
func (tr *tracer) traceCommon(v ssa.Value, st traceState) verdict {
	switch val := v.(type) {
	case *ssa.Field, *ssa.Index:
		if found, ok := tr.traceSelectedValue(v, st); ok {
			return found
		}
	case *ssa.Extract:
		if call, ok := val.Tuple.(*ssa.Call); ok {
			if found, ok := tr.traceFuncLiteralResult(call, val.Index, st); ok {
				return found
			}
		}
		return tr.traceValue(val.Tuple, st)
	case *ssa.Phi:
		// Every edge must have context. One that leads back to the Phi, as an
		// update in a loop does, is neutral there
		return all(verdictsOf(ssaflow.LiveEdgeValues(val), func(edge ssa.Value) verdict {
			return tr.traceSource(edge, st)
		}))
	case *ssa.UnOp:
		return tr.traceUnOp(val, st)
	case *ssa.Alloc:
		return tr.traceAlloc(val, st)
	case *ssa.FreeVar:
		return tr.traceResolved(tr.resolver(st).ResolveFreeVar(val, nil), st)
	case *ssa.Parameter:
		// A pointer parameter can be updated in place; see Resolver.Resolve.
		// Otherwise, or failing that, the arguments give it
		found, ok := tr.traceAddressAt(val, nil, st)
		if !ok {
			return tr.traceArguments(val, st)
		}
		return found.or(func() verdict { return tr.traceArguments(val, st) })
	case *ssa.FieldAddr, *ssa.IndexAddr:
		// The address of a field or element is itself the receiver of a
		// pointer method, such as Logger.Info on s.log. Failing that, the
		// value it is the address in may have context
		if found, ok := tr.traceStoredValues(val, nil, st); ok {
			return found.or(func() verdict { return tr.traceValue(ssaflow.UnwrapInner(v), st) })
		}
	}

	// Handle simple wrapper types that just need inner value tracing
	if inner := ssaflow.UnwrapInner(v); inner != nil {
		return tr.traceValue(inner, st)
	}

	return no
}

// traceSelectedValue traces v, a field of a struct value or an element of an
// array value, selected from one loaded whole from an address. What is at v is
// what the stores that reach the load left at the same selection there:
//
//	t8 = *t4                // the whole struct, loaded
//	t9 = t8.Logger          // v, read by value
//
// For a value selected from a Phi of such values, each load an edge leads to
// is a read of its own, and every one must have context (see
// ssaflow.LoadedSelection).
//
// ok is false when the value it selects from is not loaded from an address
// whose stores Resolver.ResolveAt can find.
func (tr *tracer) traceSelectedValue(v ssa.Value, st traceState) (found verdict, ok bool) {
	reads, ok := ssaflow.LoadedSelection(v)
	if !ok {
		return no, false
	}
	resolved := make([]iter.Seq[ssaflow.Resolved], 0, len(reads))
	for _, rd := range reads {
		sources, ok := tr.resolver(st).ResolveAt(rd.At, rd.Load)
		if !ok {
			return no, false
		}
		resolved = append(resolved, sources)
	}
	return all(verdictsOf(resolved, func(sources iter.Seq[ssaflow.Resolved]) verdict {
		return tr.traceResolved(sources, st)
	})), true
}

// =============================================================================
// Special Value Handling
// =============================================================================

// traceUnOp handles SSA unary operations, especially pointer dereferences.
// A load reads what the stores that reach it left at its address.
func (tr *tracer) traceUnOp(unop *ssa.UnOp, st traceState) verdict {
	if unop.Op == token.MUL {
		if found, ok := tr.traceStoredValues(unop.X, unop, st); ok {
			return found
		}
	}
	return tr.traceValue(unop.X, st)
}

// traceAlloc handles SSA Alloc nodes (local variable allocation), reached
// where the read that uses it is not known, such as an edge of a Phi.
func (tr *tracer) traceAlloc(alloc *ssa.Alloc, st traceState) verdict {
	found, _ := tr.traceStoredValues(alloc, nil, st) // no when it knows nothing of alloc
	return found
}

// traceStoredValues traces the values that can be at addr when read runs,
// or at any read of addr when read is nil. ok is false when Resolver.Resolve
// knows nothing of addr.
//
// Like the edges of a Phi, every value must have context, and a value that
// is already being traced is neutral: it is an update in a loop, which keeps
// the context of the value before it.
func (tr *tracer) traceStoredValues(addr ssa.Value, read ssa.Instruction, st traceState) (found verdict, ok bool) {
	sources, ok := tr.resolver(st).Resolve(addr, read)
	if !ok {
		return no, false
	}
	return tr.traceResolved(sources, st), true
}

// traceResolved combines the verdicts of the sources a resolver found, as
// traceSource judges each: every one must have context. An unknown source
// has none, and a pointer that the resolver could not follow is traced as a
// value, through what it points to.
func (tr *tracer) traceResolved(sources iter.Seq[ssaflow.Resolved], st traceState) verdict {
	return all(func(yield func(verdict) bool) {
		for src := range sources {
			if !yield(tr.traceResolvedSource(src, st)) {
				return
			}
		}
	})
}

// traceResolvedSource traces src, one source a resolver found, for
// traceResolved.
func (tr *tracer) traceResolvedSource(src ssaflow.Resolved, st traceState) verdict {
	switch {
	case src.V == nil:
		return no
	case src.Pointer:
		return tr.traceValue(src.V, st)
	}
	return tr.traceSource(src.V, st)
}

// resolver returns a resolver for a trace in st. A parameter of a func
// literal that it resolves is in progress in the memo, as a value is, so
// that reaching it again, through a recursive call, is neutral, and a
// verdict that depends on that is kept no longer than it holds.
func (tr *tracer) resolver(st traceState) ssaflow.Resolver {
	return ssaflow.Resolver{
		Positions: tr.positions,
		Closures:  tr.closures,
		Model:     zerologapi.Model{},
		Enter: func(param *ssa.Parameter, expand func()) {
			tr.memo.trace(memoKey{v: param, st: st, param: true}, false, func() verdict {
				expand()
				return neutral
			})
		},
	}
}

// traceAddressAt traces addr, an address that read uses, such as the
// receiver of Logger.Info, which has a pointer receiver. A nil read stands
// for every read of addr. ok is false when addr is not one whose stores
// Resolver.Resolve can find.
func (tr *tracer) traceAddressAt(addr ssa.Value, read ssa.Instruction, st traceState) (found verdict, ok bool) {
	if !tr.resolver(st).ResolvesThrough(addr) {
		return no, false
	}
	return tr.traceStoredValues(addr, read, st)
}

// traceArguments traces the arguments passed for param, when its function is
// a func literal that is only ever called where it is written, as an IIFE
// is. Every call must pass an argument with context.
//
//	func(e *zerolog.Event) {
//	    e.Msg("x")              // e is the argument below
//	}(logger.Info().Ctx(ctx))
func (tr *tracer) traceArguments(param *ssa.Parameter, st traceState) verdict {
	fn := param.Parent()
	calls, ok := tr.closures.CallsOf(fn)
	if !ok || len(calls) == 0 {
		return no
	}
	idx := slices.Index(fn.Params, param)
	// An argument passed on by a recursive call, or a chain of event methods
	// on it, leads back to param, and is neutral as an update in a loop is
	return all(verdictsOf(calls, func(call ssa.CallInstruction) verdict {
		return tr.traceValue(call.Common().Args[idx], st)
	}))
}

// traceFuncLiteralResult traces the result idx of call, when call runs a
// func literal: one called on the spot as an IIFE (Immediately Invoked
// Function Expression), through a variable, or one of several a variable
// can hold. One that captures nothing is called as the function itself, not
// as a closure. Every func literal must return a value with context, with
// what call passes for each of its parameters (see summarizeLiteral). ok is
// false when call runs no func literal that is known.
func (tr *tracer) traceFuncLiteralResult(call *ssa.Call, idx int, st traceState) (found verdict, ok bool) {
	fns, ok := tr.funcLiteralsCalled(call)
	if !ok {
		return no, false
	}
	return all(verdictsOf(fns, func(fn *ssa.Function) verdict {
		return all(verdictsOf(tr.summarizeLiteral(fn, idx, st), func(src traceSummarySource) verdict {
			return tr.traceLiteralSource(src, call)
		}))
	})), true
}

// funcLiteralsCalled returns the func literals that call may run, or not ok
// when it may run one that is not known, or none.
func (tr *tracer) funcLiteralsCalled(call *ssa.Call) ([]*ssa.Function, bool) {
	fns, ok := tr.closures.FuncLiteralsOf(call.Call.Value, make(map[ssa.Value]bool))
	if sfn := call.Call.StaticCallee(); sfn != nil {
		fns, ok = []*ssa.Function{sfn}, sfn.Parent() != nil
	}
	return fns, ok && len(fns) > 0
}

// traceLiteralSource traces src, a source of what a func literal returns, as
// the result of call: a parameter is the argument call passes, and a read of
// one what call passes there.
//
//	id := func(e *zerolog.Event) *zerolog.Event { return e }
//	a := id(logger.Info().Ctx(ctx)) // a is this argument
//	b := id(logger.Info())          // and b this one
func (tr *tracer) traceLiteralSource(src traceSummarySource, call *ssa.Call) verdict {
	switch {
	case src.param != nil:
		return tr.traceResolved(tr.resolver(src.st).ResolveParam(*src.param, call), src.st)
	case src.arg:
		return tr.traceValue(traceLiteralArg(src.v, call), src.st)
	case src.v == nil:
		return no
	}
	return tr.traceValue(src.v, src.st)
}

// traceLiteralArg returns the argument that call passes for param, a
// parameter of the func literal call runs. A func literal has no receiver,
// and its free variables are not among its parameters, so call passes one
// argument for each parameter, in order.
func traceLiteralArg(param ssa.Value, call ssa.CallInstruction) ssa.Value {
	p := param.(*ssa.Parameter)
	return call.Common().Args[slices.Index(p.Parent().Params, p)]
}

// =============================================================================
// Func Literal Summaries
// =============================================================================

// traceSummarySource is one source of what a func literal returns, the same for
// every call of it (see traceLiteralSource).
type traceSummarySource struct {
	// v is a value traced as it is, nil for one not known, or, with arg, a
	// parameter of the func literal.
	v ssa.Value
	// arg reports that the source is the argument passed for v.
	arg bool
	// param, when not nil, is a read of a parameter of the func literal, and
	// the source is what a call passes there.
	param *ssaflow.ResolvedParam
	// st is the state to trace the source in.
	st traceState
}

// traceSummarySourceKey is a traceSummarySource that can be compared.
type traceSummarySourceKey struct {
	v     ssa.Value
	arg   bool
	param ssaflow.ResolvedParamKey
	st    traceState
}

// key returns the key of src.
func (src traceSummarySource) key() traceSummarySourceKey {
	k := traceSummarySourceKey{v: src.v, arg: src.arg, st: src.st}
	if src.param != nil {
		k.param = src.param.Key()
	}
	return k
}

// traceSummary is what a func literal returns, as its sources, in the
// order found.
type traceSummary struct {
	// key is what it is kept for.
	key traceSummaryKey
	// sources are the sources found so far.
	sources []traceSummarySource
	// found holds the key of each source.
	found map[traceSummarySourceKey]bool
	// depth is the depth of the func literal on the stack of those being
	// summarized, or -1 when it is not on it.
	depth int
	// final reports that the sources are all there are. A summary off the
	// stack that is not final is in a group of func literals that call each
	// other, whose first one is still on the stack (see summarizeLiteral).
	final bool
	// gen is the pass of the group it was last walked in.
	gen int
	// low is, for one that is not final, the depth of a summary of its
	// group that is on the stack.
	low int
}

// add adds src, unless it is there already.
func (s *traceSummary) add(src traceSummarySource) {
	if k := src.key(); !s.found[k] {
		s.found[k] = true
		s.sources = append(s.sources, src)
	}
}

// traceSummaryKey is what a summary is kept for: a result of a func
// literal, in a trace state.
type traceSummaryKey struct {
	fn  *ssa.Function
	idx int
	st  traceState
}

// traceSummaries keeps the summary of each func literal result, and the
// stack of those being summarized.
type traceSummaries struct {
	// done holds the summary of each key: final, on the stack, or in a
	// group still in progress.
	done map[traceSummaryKey]*traceSummary
	// depth is the number of summaries on the stack.
	depth int
	// low is the lowest depth of a summary on the stack that the one on top
	// read so far, or math.MaxInt for none.
	low int
	// gen counts the passes over groups, so that a summary of a group is
	// walked once in each.
	gen int
	// grew reports that a summary that is not final gained a source in the
	// pass over the group on top.
	grew bool
	// open holds the summaries off the stack that are not final, in the
	// order they were last walked.
	open []*traceSummary
}

// summarizeLiteral returns the sources of the result idx of fn, traced in
// st, the same for every call of fn. A parameter that fn returns, a chain of
// event methods on one, a Phi of such values, what fn reads back from memory,
// and what fn gets from a call of a func literal, itself included, are left
// for each call to give (see summarizeValue).
//
// Func literals that call each other, or one that calls itself, make a group
// (a strongly connected component), found as Tarjan's algorithm finds one:
// a summary reads what is found so far for another one still on the stack,
// and the first of the group on the stack is the last to be done. That one
// walks the group again, each summary in it once a pass, until no summary in
// it gains a source. Each pass finds at least what the last did, and there
// are as many sources as values in the package, so it ends, after as many
// passes as there are sources at most. A summary of the group is kept between
// passes, and is final with the first one. One not walked in the last pass is
// dropped, to be found again on its own.
func (tr *tracer) summarizeLiteral(fn *ssa.Function, idx int, st traceState) []traceSummarySource {
	sums := &tr.summaries
	key := traceSummaryKey{fn: fn, idx: idx, st: st}
	s, ok := sums.done[key]
	switch {
	case !ok:
		s = &traceSummary{key: key, found: make(map[traceSummarySourceKey]bool)}
		sums.done[key] = s
	case s.final:
		return s.sources
	case s.depth >= 0:
		sums.low = min(sums.low, s.depth)
		return s.sources
	case s.gen == sums.gen:
		sums.low = min(sums.low, s.low)
		return s.sources
	}
	depth := sums.depth
	s.depth = depth
	sums.depth++
	outer, outerGrew, open := sums.low, sums.grew, len(sums.open)
	sums.low = math.MaxInt
	for {
		sums.grew = false
		passGen, n := sums.gen, len(s.sources)
		s.gen = passGen
		tr.summarizePass(fn, idx, st, s)
		sums.grew = sums.grew || len(s.sources) > n
		if sums.low != depth || !sums.grew {
			break
		}
		sums.gen++
	}
	sums.depth--
	low := sums.low
	s.depth = -1
	if low >= depth {
		// The first of its group: the group is done, but for a summary the
		// last pass did not walk, which read less than the group has now
		for _, m := range sums.open[open:] {
			switch {
			case m.gen >= s.gen:
				m.final = true
			case sums.done[m.key] == m:
				delete(sums.done, m.key)
			}
		}
		sums.open = sums.open[:open]
		s.final = true
		sums.low, sums.grew = outer, outerGrew
		return s.sources
	}
	// In a group whose first one is lower on the stack
	for _, m := range sums.open[open:] {
		m.low = low
	}
	s.low = low
	sums.open = append(sums.open, s)
	sums.low, sums.grew = min(outer, low), outerGrew || sums.grew
	return s.sources
}

// summarizePass walks fn once for s, the summary of its result idx in st.
// Each return is walked on its own, as a parameter it returns is what is at
// that return (see summarizeSteps).
func (tr *tracer) summarizePass(fn *ssa.Function, idx int, st traceState, s *traceSummary) {
	entered := make(map[*ssa.Parameter]bool)
	for instr := range ssaflow.InstrsIn(fn) {
		ret, ok := instr.(*ssa.Return)
		switch {
		case !ok:
		case idx < len(ret.Results):
			// A result of another type, such as an interface, is traced
			// through to the value it holds
			w := &traceSummaryWalk{fn: fn, ret: ret, sum: s, seen: make(map[memoKey]bool), entered: entered}
			tr.summarizeValue(ret.Results[idx], st, w)
		default:
			s.add(traceSummarySource{st: st})
		}
	}
}

// traceSummaryWalk is a walk back from ret, a return of a func literal, fn,
// for its summary: the values seen, and the parameters of other func
// literals being resolved.
type traceSummaryWalk struct {
	fn      *ssa.Function
	ret     *ssa.Return
	sum     *traceSummary
	seen    map[memoKey]bool
	entered map[*ssa.Parameter]bool
}

// literalResolver returns a resolver for w, in st, which leaves a read of a
// parameter of w.fn for each call to give. It marks a parameter of another
// func literal as being resolved in w, not in the memo, so that a trace in
// progress elsewhere leaves out nothing from it.
func (tr *tracer) literalResolver(w *traceSummaryWalk, st traceState) ssaflow.Resolver {
	r := tr.resolver(st)
	r.Summarized = w.fn
	r.Enter = func(param *ssa.Parameter, expand func()) {
		if w.entered[param] {
			return
		}
		w.entered[param] = true
		expand()
		delete(w.entered, param)
	}
	return r
}

// summarizeValue adds the sources of v, traced in st, to the summary of
// w.fn, with a parameter of w.fn left for each call to give:
//
//   - A parameter that is not an address the trace goes through (see
//     Resolver.ResolvesThrough) is the argument a call passes for it. One
//     that is, a pointer, is the pointer a call passes, so it takes the
//     sources of what the stores of w.fn that reach w.ret left there, with
//     what a call passed there left for each call.
//   - A call of an event method that the trace follows to its receiver
//     takes the receiver's sources, as traceUncached does. One that sets the
//     context is traced as it is, as traceUncached does.
//   - A Phi takes the sources of its edges, but a nil event.
//   - A call of a func literal takes the sources of what it returns, with
//     what this call passes for each of its parameters (see
//     summarizeLiteralCall).
//   - A load takes the sources of what the stores that reach it left, with
//     a read of a parameter of w.fn left for each call (see
//     Resolver.Summarized).
//
// Any other value, and a value of another function, is traced as it is,
// through every call of a func literal it reads a parameter of.
func (tr *tracer) summarizeValue(v ssa.Value, st traceState, w *traceSummaryWalk) {
	var parent *ssa.Function
	switch val := v.(type) {
	case ssa.Instruction:
		parent = val.Parent()
	case *ssa.Parameter:
		parent = val.Parent()
	}
	key := memoKey{v: v, st: st}
	switch {
	case parent != w.fn:
		w.sum.add(traceSummarySource{v: v, st: st})
		return
	case w.seen[key]:
		return // A loop adds nothing
	}
	w.seen[key] = true
	if !tr.summarizeSteps(v, st, w) {
		w.sum.add(traceSummarySource{v: v, st: st})
	}
}

// summarizeSteps adds the sources of v, a value of w.fn, as summarizeValue
// says, and reports whether it found any way to; when not, v is a source.
func (tr *tracer) summarizeSteps(v ssa.Value, st traceState, w *traceSummaryWalk) bool {
	switch val := v.(type) {
	case *ssa.Parameter:
		if !tr.resolver(st).ResolvesThrough(val) {
			w.sum.add(traceSummarySource{v: val, arg: true, st: st})
			return true
		}
		// A pointer returned is the one the call passes, and what is there
		// is what the stores of w.fn that reach the return left, or what
		// the call passed there
		sources, ok := tr.literalResolver(w, st).Resolve(val, w.ret)
		if ok {
			tr.summarizeResolved(sources, st, w)
		}
		return ok
	case *ssa.Phi:
		for _, edge := range ssaflow.LiveEdgeValues(val) {
			if !ssaflow.IsNilConst(edge) && !tr.givesNil(edge, st) {
				tr.summarizeValue(edge, st, w)
			}
		}
		return true
	case *ssa.Call:
		c, declared := tr.calleeOf(&val.Call)
		if !declared {
			return tr.summarizeLiteralCall(val, 0, st, w)
		}
		next, ok := st.receiverState(c.api)
		if st.setsCtx(c.api) || !ok || c.Recv == nil || c.Embedded != nil || c.Read != nil ||
			tr.resolver(st).ResolvesThrough(c.Recv) {
			return false
		}
		tr.summarizeValue(c.Recv, next, w)
		return true
	case *ssa.Extract:
		call, ok := val.Tuple.(*ssa.Call)
		return ok && tr.summarizeLiteralCall(call, val.Index, st, w)
	case *ssa.UnOp:
		if val.Op != token.MUL {
			return false
		}
		sources, ok := tr.literalResolver(w, st).Resolve(val.X, val)
		if ok {
			tr.summarizeResolved(sources, st, w)
		}
		return ok
	}
	return false
}

// summarizeLiteralCall adds the sources of the result idx of call, a call in
// w.fn, when it runs func literals that are known: the sources each one
// returns, with what call passes for its parameters. It reports whether call
// runs such func literals.
func (tr *tracer) summarizeLiteralCall(call *ssa.Call, idx int, st traceState, w *traceSummaryWalk) bool {
	fns, ok := tr.funcLiteralsCalled(call)
	if !ok {
		return false
	}
	for _, fn := range fns {
		for _, src := range tr.summarizeLiteral(fn, idx, st) {
			switch {
			case src.param != nil:
				tr.summarizeResolved(tr.literalResolver(w, src.st).ResolveParam(*src.param, call), src.st, w)
			case src.arg:
				tr.summarizeValue(traceLiteralArg(src.v, call), src.st, w)
			default:
				w.sum.add(src)
			}
		}
	}
	return true
}

// summarizeResolved adds the sources of each value a resolver found, as
// traceResolvedSource judges them: a nil event adds none, an unknown one is
// a source that is not known, and a pointer that the resolver could not
// follow is traced as it is.
func (tr *tracer) summarizeResolved(sources iter.Seq[ssaflow.Resolved], st traceState, w *traceSummaryWalk) {
	for src := range sources {
		switch {
		case src.Param != nil:
			w.sum.add(traceSummarySource{param: src.Param, st: st})
		case src.V == nil:
			w.sum.add(traceSummarySource{st: st})
		case src.Pointer:
			w.sum.add(traceSummarySource{v: src.V, st: st})
		case ssaflow.IsNilConst(src.V) || tr.givesNil(src.V, st):
		default:
			tr.summarizeValue(src.V, st, w)
		}
	}
}

// receiverHasCtx reports whether the event c runs on, the receiver of the
// terminator at, has context: its chain has a Ctx call, or one runs on it in
// place before at, and no Ctx call given a fresh context runs on it in place
// after that (see eventIndex.eventCtxSetInPlace). For a method expression of
// a promoted method, the event is read from the struct it is embedded in.
//
// A receiver that a closure reads from a variable it captures (see
// Closures.CalleeOf) is asked of the Ctx calls in place both in the closure,
// before at, and where the closure runs. With context in the chain, neither
// may give a fresh context last. Without it, either may set it.
//
//declscope:shared // checker.go asks this of each terminator
func (tr *tracer) receiverHasCtx(c callee, at ssa.Instruction) bool {
	inChain := tr.traceCalleeReceiver(c, at, traceEvent) == yes
	hasCtx := func(v ssa.Value) bool {
		return tr.traceValue(v, traceEvent) == yes
	}
	if c.Read == nil {
		return tr.events.eventCtxSetInPlace(c, at, inChain, hasCtx)
	}
	inClosure := tr.events.eventCtxSetInPlace(c.readAtCall(at), at, inChain, hasCtx)
	if inClosure != inChain {
		return inClosure
	}
	return tr.events.eventCtxSetInPlace(c, c.Read, inChain, hasCtx)
}

// traceCalleeReceiver traces the receiver of c, which call runs, as
// traceReceiver does, or through the struct it is embedded in. A receiver
// bound where a closure is made is read there (see Callee.ReadAt).
func (tr *tracer) traceCalleeReceiver(c callee, call ssa.Instruction, st traceState) verdict {
	call = c.ReadAt(call)
	if c.Embedded != nil {
		return tr.traceEmbeddedReceiver(c, call, st)
	}
	return tr.traceReceiver(c.Recv, call, st)
}

// traceEmbeddedReceiver traces the receiver of c, a method expression of a
// promoted method, which call runs. c.Recv is the struct the receiver is
// embedded in, or a pointer to it, and the receiver is what the stores that
// reach call left at the embedded fields of it:
//
//	t5 = *t1                               // the struct, loaded
//	t6 = (myEvent).Msg$thunk(t5, "x")      // reads t1.Event
//
// The struct must be loaded from an address, or be a pointer, whose stores
// Resolver.ResolveEmbedded can find. Otherwise nothing is found.
func (tr *tracer) traceEmbeddedReceiver(c callee, call ssa.Instruction, st traceState) verdict {
	addr, typ, read, ok := c.EmbeddedStart(call)
	if !ok {
		return no
	}
	at, _ := ssaflow.PlaceOf(addr)
	return tr.traceResolved(tr.resolver(st).ResolveEmbedded(at, typ, c.Embedded, read, call), st)
}

// traceReceiver traces recv, the receiver of call, a method call. It is the
// first argument, or what a method value is bound to. A pointer receiver that
// is a variable, or a field or element of one, holds what the stores that
// reach the call left there.
func (tr *tracer) traceReceiver(recv ssa.Value, call ssa.Instruction, st traceState) verdict {
	if found, ok := tr.traceAddressAt(recv, call, st); ok {
		return found
	}
	return tr.traceValue(recv, st)
}
