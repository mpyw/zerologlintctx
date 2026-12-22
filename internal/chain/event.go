// event.go tells which event a value of a chain is, and whether Event.Ctx
// runs on that event in place, with its result unused or not. Event.Ctx sets
// the context on the event it runs on, and returns that same event:
//
//	e := logger.Info()
//	e.Ctx(ctx)              // sets the context of e
//	e.Str("k", "v").Msg("x")
//
// An event is known by its origin, the call that makes it. A Ctx call counts
// for a terminator when it runs on a value with the same origin, on every
// path from the origin to the terminator. ssaflow.Resolver finds what a read
// from memory sees, so an event in a variable or a field is the same event at
// each read, until another one is stored there.
//
// An origin in a loop makes an event on each run. A value that holds the
// event of an earlier run, as one kept from the last iteration does, is not
// the same event as one that holds the latest (see eventRuns).
//
// A Ctx call given a fresh context.Background() or TODO() replaces the
// context of the event too, so the last Ctx call on a path decides:
//
//	e := logger.Info().Ctx(ctx)
//	e.Ctx(context.TODO())   // replaces ctx
//	e.Msg("x")              // reported

package chain

import (
	"iter"
	"slices"

	"golang.org/x/tools/go/ssa"

	"github.com/mpyw/zerologlintctx/internal/ssaflow"
	"github.com/mpyw/zerologlintctx/internal/zerologapi"
)

// eventOrigin walks v back through the methods of the event that return the
// event they run on, such as Event.Str and Event.Ctx, to the value that made
// it. Event.CreateDict returns another event, so it is not followed back.
// Neither is Event.Discard, which returns nil, nor a promoted method of an
// event embedded in a struct.
func eventOrigin(v ssa.Value, closures *ssaflow.Closures) ssa.Value {
	for {
		call, ok := v.(*ssa.Call)
		if !ok {
			return v
		}
		c, ok := calleeOf(&call.Call, closures)
		if !ok || c.Recv == nil || c.Embedded != nil || !c.returnsSameEvent() {
			return v
		}
		v = c.Recv
	}
}

// eventSource is one event a value can be: the value that made it, or, when
// v is nil, the one the function cannot tell that is at the place at, such as
// the one the caller passed through a pointer parameter. Two reads of the same
// place that see only such an event see the same one.
type eventSource struct {
	v  ssa.Value
	at ssaflow.PlaceKey
}

// eventSources is a set of events, in the order they were found.
type eventSources struct {
	list []eventSource
	set  map[eventSource]bool
}

// add adds src, unless it is in the set already.
func (s *eventSources) add(src eventSource) {
	if s.set[src] {
		return
	}
	if s.set == nil {
		s.set = make(map[eventSource]bool)
	}
	s.set[src] = true
	s.list = append(s.list, src)
}

// has reports whether src is in the set.
func (s *eventSources) has(src eventSource) bool {
	return s.set[src]
}

// eventStep is what a value of a chain is one step back: other values that
// are the same event, and the events it can be that go back no further.
type eventStep struct {
	next    []ssa.Value
	sources []eventSource
	// read is the place the value is read from, for a read from memory.
	read *ssaflow.PlaceKey
	// readVariable reports that read is an element at an index that is not
	// a constant.
	readVariable bool
	// more are the other steps the value is too, each a read of its own, for
	// a value selected from a Phi of struct or array values.
	more []eventStep
	// load is the load a step of more reads from, and through the edges of
	// Phis the value loaded is taken through, as ssaflow.LoadedRead has them.
	load    ssa.Instruction
	through []ssaflow.LoadedEdge
	// nilable reports that the value can be nil here: it is nil, a Phi with
	// a nil edge, or a read that can see nil stored.
	nilable bool
}

// eventCtxCall is a call of Event.Ctx, and the events it can run on.
type eventCtxCall struct {
	call    *ssa.Call
	sources *eventSources
	// fresh reports that the call is given a fresh context (see
	// isFreshContext), which replaces the context of the event.
	fresh bool
	// recv is the step back from the receiver.
	recv eventStep
	// value is the receiver, when the call runs on it as it is: not a
	// promoted method of an embedded field, nor a Ctx call in a func literal.
	// Two calls on one value run on one event while nothing between them
	// makes the value again (see eventCtxCall.undoneBy).
	value ssa.Value
	// mayNil reports that the receiver can be nil on some run that gets to
	// the call (see eventIndex.mayNil and ssaflow.NonNilAt), when the call
	// writes no event.
	mayNil bool
	// nilChecked reports that the receiver can be nil, but not where the
	// call runs, by a nil check on it (see eventQuery.onRunOf).
	nilChecked bool
	// memory reports that the receiver is read from memory on the way back
	// to its events.
	memory bool
	// inner is the Ctx call in a func literal that this one runs, for one
	// made at a call of the func literal (see eventIndex.addClosureCtxCalls).
	inner *eventCtxCall
	// runs is what eventIndex.ctxRunsOf finds runs in, built at the first
	// source asked about.
	runs *eventRunGraph
}

// eventCtxCalls are the calls of Event.Ctx of a function, and those given a
// context that is not fresh that a func literal called in place runs, at each
// call of it (see eventIndex.addClosureCtxCalls).
type eventCtxCalls struct {
	// at holds the calls that run at each instruction.
	at map[ssa.Instruction][]*eventCtxCall
	// on holds the calls given a context that is not fresh that can run on
	// each event.
	on map[eventSource][]*eventCtxCall
	// fresh reports that one of the calls is given a fresh context.
	fresh bool
}

// eventCtxFound is what a Ctx call at an instruction does to an event.
type eventCtxFound int

const (
	// eventCtxNone is no Ctx call on the event.
	eventCtxNone eventCtxFound = iota
	// eventCtxSet is a Ctx call that sets the context in scope.
	eventCtxSet
	// eventCtxFresh is a Ctx call that replaces the context with a fresh one.
	eventCtxFresh
)

// eventReturnPath is the state of a path of the walk from a deferred
// terminator to the returns (see eventQuery.ctxSetAfterDefer): the last Ctx
// call on the event on the path, or eventCtxNone for none, the receiver while
// it holds the deferred event there, or else nil, and a Phi that took the
// receiver on the path, or nil (see eventQuery.carriedOn).
type eventReturnPath struct {
	found   eventCtxFound
	carried ssa.Value
	via     *ssa.Phi
	// undo is the receiver of the Ctx call given a fresh context that found
	// is, while no Ctx call given the context in scope has run after it on
	// the path, and nothing has made the value again. before is what found
	// was before that call. A Ctx call on undo given the context in scope
	// undoes it (see eventCtxCall.undoneBy).
	undo   ssa.Value
	before eventCtxFound
	// first is the receiver of the first Ctx call given the context in scope
	// after the defer statement on the path, as eventCtxCall.value has it,
	// when no path from the defer statement makes it, and seen reports that
	// the path passed such a call. The walk back from the defer statement
	// starts with first as eventPath.set, as the walk back from a return
	// gets there with it (see eventQuery.ctxSetAfterDefer).
	first ssa.Value
	seen  bool
}

// eventIndex finds the events each value of a chain can be, and keeps what it
// found, which depends on the SSA alone.
//
//declscope:shared // tracing.go keeps one per tracer
type eventIndex struct {
	// positions finds where each instruction is in its block.
	//
	//declscope:private
	positions ssaflow.Positions
	// closures indexes the closures and func literals of the package.
	//
	//declscope:private
	closures *ssaflow.Closures
	// places keys the places read through a pointer that is not in a
	// variable, whose events resolve cannot follow.
	//
	//declscope:private
	places *ssaflow.MatchedPlaces
	// steps holds the step back of each value asked about.
	//
	//declscope:private
	steps map[ssa.Value]eventStep
	// sources holds the events each value asked about can be.
	//
	//declscope:private
	sources map[ssa.Value]*eventSources
	// carried holds what each value that a path can carry in place of a
	// receiver is read through (see eventQuery.carriedBy).
	//
	//declscope:private
	carried map[ssa.Value]eventCarried
	// picked holds the events each load through a Phi of pointers can be, on
	// each edge of the Phi (see eventIndex.pickedSources).
	//
	//declscope:private
	picked map[eventPicked]*eventSources
	// ctxCalls holds the Ctx calls of each function asked about.
	//
	//declscope:private
	ctxCalls map[*ssa.Function]*eventCtxCalls
	// active holds the parameters of func literals being resolved.
	//
	//declscope:private
	active map[*ssa.Parameter]bool
	// loops holds, for each origin asked about, whether it can run again
	// after it runs, in a loop.
	//
	//declscope:private
	loops map[ssa.Instruction]bool
	// reachable holds the test of eventIndex.reaches for each point and
	// origin asked about.
	//
	//declscope:private
	reachable map[eventReach]func(ssaflow.WalkPoint) bool
	// ctxRuns holds the runs each Ctx call can run on, for each origin in a
	// loop asked about.
	//
	//declscope:private
	ctxRuns map[eventCtxRun]*eventRuns
	// edgesOf holds, for each function asked about, the edges of its Phis
	// that each Phi is (see eventIndex.phiEdgesOf).
	//
	//declscope:private
	edgesOf map[*ssa.Function]map[*ssa.Phi][]*ssa.BasicBlock
	// kept holds the blocks found by eventIndex.viaKept for each Phi asked
	// about.
	//
	//declscope:private
	kept map[*ssa.Phi]map[*ssa.BasicBlock]bool
	// work counts the values expanded, the instructions and edges walked,
	// and the events compared, which the tests bound.
	//
	//declscope:private
	work int
}

// newEventIndex creates an index with nothing found yet.
//
//declscope:shared // tracing.go creates one per tracer
func newEventIndex(positions ssaflow.Positions, closures *ssaflow.Closures) *eventIndex {
	return &eventIndex{
		positions: positions,
		closures:  closures,
		places:    ssaflow.NewMatchedPlaces(),
		steps:     make(map[ssa.Value]eventStep),
		sources:   make(map[ssa.Value]*eventSources),
		carried:   make(map[ssa.Value]eventCarried),
		picked:    make(map[eventPicked]*eventSources),
		ctxCalls:  make(map[*ssa.Function]*eventCtxCalls),
		active:    make(map[*ssa.Parameter]bool),
		loops:     make(map[ssa.Instruction]bool),
		reachable: make(map[eventReach]func(ssaflow.WalkPoint) bool),
		ctxRuns:   make(map[eventCtxRun]*eventRuns),
		edgesOf:   make(map[*ssa.Function]map[*ssa.Phi][]*ssa.BasicBlock),
		kept:      make(map[*ssa.Phi]map[*ssa.BasicBlock]bool),
	}
}

// eventCtxSetInPlace reports whether the event that c, the terminator at,
// runs on has context at at, by the Ctx calls that run on it in place. The
// last Ctx call on a path decides. inChain tells that the chain of the
// receiver has context of its own, which holds on a path with no Ctx call:
//
//   - With inChain, no path to at may end with a Ctx call given a fresh
//     context.
//   - Without it, every path to at must pass a Ctx call given the context in
//     scope, after the event is made, and no fresh one after that.
//
// For a deferred terminator, what holds at each return after the defer
// statement decides, since the terminator runs there:
//
//	e := logger.Info()
//	defer e.Msg("x")        // runs at the return, after Ctx
//	e.Ctx(ctx)
//
// Each event the receiver can be must have context, on the paths that carry
// it. hasCtx tells whether a value has context of its own, which a path that
// stores it, or takes it at a Phi, needs no Ctx call for.
//
//declscope:shared // tracing.go asks this of each terminator
func (ix *eventIndex) eventCtxSetInPlace(c callee, at ssa.Instruction, inChain bool, hasCtx func(ssa.Value) bool) bool {
	calls := ix.ctxCallsIn(at.Parent())
	if len(calls.at) == 0 || inChain && !calls.fresh {
		return inChain // No Ctx call that changes the context
	}
	q := ix.queryOf(c, at, hasCtx, calls)
	if len(q.sources.list) == 0 {
		return inChain
	}
	before := ssaflow.WalkPointBefore(at, ix.positions)
	d, deferred := at.(*ssa.Defer)
	for _, src := range q.sources.list {
		var set bool
		if deferred {
			set = q.ctxSetAfterDefer(src, d, before, inChain)
		} else {
			set = q.ctxSetBefore(src, before, nil, inChain)
		}
		if !set {
			return false
		}
	}
	return true
}

// ctxSetBefore reports whether src has context at before, by the last Ctx
// call on src on each path that carries it there. inChain tells that src has
// context with no Ctx call, as eventIndex.eventCtxSetInPlace has it. set is
// what each path starts with as eventPath.set.
func (q *eventQuery) ctxSetBefore(src eventSource, before ssaflow.WalkPoint, set ssa.Value, inChain bool) bool {
	if inChain {
		return !q.freshCtxLastBefore(src, before, set)
	}
	return q.ctxRunsBefore(src, before, set)
}

// eventQuery is what a terminator runs on: the events it can be, and the
// values it is read through, which a path takes one of the events by.
type eventQuery struct {
	ix     *eventIndex
	fn     *ssa.Function
	hasCtx func(ssa.Value) bool
	// at is the terminator, and recv the step back from its receiver.
	at   ssa.Instruction
	recv eventStep
	// logAt is where the event is logged: at, or for a deferred terminator,
	// the return a walk is for (see eventQuery.loggedAt). Only a Ctx call
	// given a fresh context that can run before it counts (see
	// eventQuery.freshCallCanRunOn). With none, every one counts.
	logAt ssa.Instruction
	// runs holds the runs the receiver can hold of each source asked about.
	runs map[eventSource]*eventRuns
	// graph is what runs is found in, built at the first source asked about.
	graph *eventRunGraph
	// calls are the Ctx calls of the function.
	calls *eventCtxCalls
	// withinOf holds, for each Ctx call looked at, whether it runs on no
	// event the receiver cannot be.
	withinOf map[*eventCtxCall]bool
	// freshCan holds, for each event asked about, whether a Ctx call given a
	// fresh context can run on it before logAt.
	freshCan map[eventSource]bool
	// sources are the events the receiver can be.
	sources *eventSources
	// values are the values the receiver is the same event as, back to the
	// sources: the Phis it takes an edge of, and the values stored where it
	// is read from.
	values map[ssa.Value]bool
	// reads are the places it is read from on the way.
	reads map[ssaflow.PlaceKey]bool
	// picks are the loads of values through a Phi of pointers.
	picks []eventPick
	// current are the values of values whose Phis decide the edges a path
	// takes, while it carries this value (see eventIndex.currentIn).
	current map[ssa.Value]bool
	// now is where the receiver is read from, on a path that has not passed
	// a store there (see eventIndex.readNowOf).
	now eventReadNow
}

// eventCarried is what a value a path carries is read through, as
// eventQuery.values and eventQuery.reads are for the receiver, and the loads
// of it through a Phi of pointers.
type eventCarried struct {
	values map[ssa.Value]bool
	reads  map[ssaflow.PlaceKey]bool
	picks  []eventPick
	// current are the values of values whose Phis decide the edges a path
	// takes, while it carries this value (see eventIndex.currentIn).
	current map[ssa.Value]bool
	// now is where the value is read from, on a path that has not passed a
	// store there (see eventIndex.readNowOf).
	now eventReadNow
}

// eventReadNow is where a value a path carries is read from, on a path that
// has not passed a store there (see eventIndex.readNowOf).
type eventReadNow struct {
	reads map[ssaflow.PlaceKey]bool
	// onlyRead reports that the value is no other event than the one read
	// from reads, a field of an Alloc that only the stores the walk sees
	// write to (see eventOnlyFieldsOf). A path that gets to where an event is
	// made without passing a store of it there does not carry that event.
	onlyRead bool
}

// eventPick is a load of an event through a Phi of pointers, such as h.e for
// h := &holder{e}; if cond { h = q }, which reads another place on each edge.
type eventPick struct {
	load *ssa.UnOp
	phi  *ssa.Phi
	at   ssaflow.Place
	// unknown is the key of the event the function cannot tell at at (see
	// eventIndex.resolvedStep).
	unknown ssaflow.PlaceKey
}

// eventPicked is a load of eventPick, and the edge of its Phi a path takes.
type eventPicked struct {
	load *ssa.UnOp
	edge int
}

// eventPath is the state of a path of a walk back from a terminator: the
// value it carries in place of the receiver (see eventQuery.carriedInto), or
// nil for the receiver, and the event it carries. That is the event the walk
// is for, but for one the function cannot tell, read through a Phi of
// pointers: before the Phi, it is the one at the place the edge the path
// takes reads (see eventQuery.sourcePicked).
type eventPath struct {
	carried ssa.Value
	src     eventSource
	// picked reports that src is one picked so.
	picked bool
	// set is the receiver of the first Ctx call given the context in scope
	// after this point on the path, when nothing between makes it again, or
	// nil (see eventCtxCall.undoneBy).
	set ssa.Value
}

// queryOf finds the events that c, the terminator at, can run on.
func (ix *eventIndex) queryOf(c callee, at ssa.Instruction, hasCtx func(ssa.Value) bool, calls *eventCtxCalls) *eventQuery {
	q := &eventQuery{
		ix:       ix,
		fn:       at.Parent(),
		hasCtx:   hasCtx,
		at:       at,
		recv:     ix.calleeStep(c, at),
		runs:     make(map[eventSource]*eventRuns),
		calls:    calls,
		withinOf: make(map[*eventCtxCall]bool),
		freshCan: make(map[eventSource]bool),
		values:   make(map[ssa.Value]bool),
		reads:    make(map[ssaflow.PlaceKey]bool),
	}
	q.sources = ix.expand(q.recv, q.values, q.reads)
	q.picks = ix.picksIn(q.values)
	q.current = ix.currentIn(q.recv)
	q.now = ix.readNowOf(q.carriedValue(nil), q.recv, q.reads)
	if _, deferred := at.(*ssa.Defer); !deferred {
		q.logAt = at
	}
	return q
}

// loggedAt returns q for a deferred terminator, for the walk from ret, a
// return the terminator runs at: only a Ctx call given a fresh context that
// can run before ret counts, or every one for no ret. The two share what they
// found, but for that.
func (q *eventQuery) loggedAt(ret ssa.Instruction) *eventQuery {
	at := *q
	at.logAt = ret
	at.freshCan = make(map[eventSource]bool)
	return &at
}

// ctxCallOn tells what instr does to src as a Ctx call, on a path that
// carries carried in place of the receiver there, as eventQuery.carriedValue
// has it, and set as eventPath.set:
//
//   - eventCtxSet, for a call given the context in scope that runs on src on
//     every run that gets there (see eventQuery.counts). Unless anyRun is
//     set, the value must also be able to hold the same run of src as the
//     receiver.
//   - eventCtxFresh, for a call given a fresh context that can run on src,
//     on the same run of src as the receiver, or on carried, a Phi (see
//     eventQuery.onCarried), and that set does not undo. With anyRun set,
//     none is.
//
// Otherwise, it is eventCtxNone.
func (q *eventQuery) ctxCallOn(instr ssa.Instruction, src eventSource, carried, set ssa.Value, anyRun bool) eventCtxFound {
	for _, cc := range q.calls.at[instr] {
		switch {
		case cc.fresh:
			if !anyRun && !cc.undoneBy(set) && (q.freshOn(cc, src, carried) || q.onCarried(cc, carried)) {
				return eventCtxFresh
			}
		case q.counts(cc, src, carried) && (anyRun || q.onRunOf(cc, src, carried)):
			return eventCtxSet
		}
	}
	return eventCtxNone
}

// undoneBy reports whether cc, a Ctx call given a fresh context, runs on set,
// the receiver of the first Ctx call given the context in scope after it on
// a path, with nothing between that makes set again. On every run, the two
// calls run on the event that set is, so the second gives that event back
// the context in scope, and the two leave every event as it was before them
// or with the context in scope (#467):
//
//	f := logger.Info().Ctx(ctx)
//	if a {
//	    f = logger.Warn().Ctx(ctx)
//	}
//	e := logger.Error().Ctx(ctx)
//	if b {
//	    e = f
//	}
//	f.Ctx(context.Background()) // replaces the context of the event f is
//	f.Ctx(ctx)                  // and sets it again, whichever event that is
//	e.Msg("x")                  // OK
//
// A Phi is made again where its block runs, as around a loop, and then holds
// another event.
func (cc *eventCtxCall) undoneBy(set ssa.Value) bool {
	return set != nil && cc.value == set
}

// valueAt returns the receiver of the Ctx call at instr given a fresh
// context, with fresh, or the context in scope, without, as
// eventCtxCall.value has it, or nil.
func (q *eventQuery) valueAt(instr ssa.Instruction, fresh bool) ssa.Value {
	for _, cc := range q.calls.at[instr] {
		if cc.fresh == fresh && cc.value != nil {
			return cc.value
		}
	}
	return nil
}

// carrySet has the path p, going back past instr, forget eventPath.set where
// instr makes it, and take the receiver of a Ctx call at instr given the
// context in scope as it.
func (q *eventQuery) carrySet(instr ssa.Instruction, p *eventPath) {
	if v, ok := instr.(ssa.Value); ok && v == p.set {
		p.set = nil
	}
	if set := q.valueAt(instr, false); set != nil {
		p.set = set
	}
}

// onRunOf reports whether cc, a Ctx call that counts for src, can run on the
// run of src that the receiver holds. A call that counts only since a nil
// check rules nil out must run on that run on every path: the check does not
// rule out the event of another run (#447):
//
//	var last *zerolog.Event // last = Phi(nil, e) at the top of the loop
//	for range n {
//	    e := logger.Info()
//	    if cond {
//	        last = e
//	    }
//	    if last != nil {
//	        last.Ctx(ctx)   // e, or e of the iteration before
//	        e.Msg("x")      // reported
//	    }
//	}
func (q *eventQuery) onRunOf(cc *eventCtxCall, src eventSource, carried ssa.Value) bool {
	runs, ctxRuns := q.runsOf(src), q.ix.ctxRunsOf(cc, src)
	if cc.nilChecked && !q.onCarriedPhi(cc, carried) {
		return runs.alwaysSameRun(ctxRuns)
	}
	return runs.sameRun(ctxRuns)
}

// freshOn reports whether cc, a Ctx call given a fresh context, can run on
// src, on the same run of src as the receiver. A call that can run on
// another event, or on nil, may replace the context of src or not, so it
// counts as one that does (#416):
//
//	o := logger.Info()
//	e := o
//	if cond {
//	    e = logger.Warn()
//	}
//	o.Ctx(ctx)
//	e.Ctx(context.Background()) // replaces the context of o when cond is false
//	o.Msg("x")                  // reported
//
// The call may run on another Phi that shares events with the receiver: an
// edge of the receiver's Phi (#431), or a Phi with the receiver as an edge
// (#438). It counts for each event the two share:
//
//	f := logger.Info().Ctx(ctx)
//	if a {
//	    f = logger.Warn().Ctx(ctx)
//	}
//	e := logger.Error().Ctx(ctx)
//	if b {
//	    e = f
//	}
//	f.Ctx(context.Background()) // with b, e is the event f is
//	e.Msg("x")                  // reported
//
// A call, or a value the path carries, read from memory keeps to a call on
// src alone (see eventQuery.carriedByMemory): the "Events stored back"
// limitation. So does a path that carries no value in place of the receiver,
// as the walk from a defer once the receiver's Phi holds another event (see
// eventQuery.carriedOn).
func (q *eventQuery) freshOn(cc *eventCtxCall, src eventSource, carried ssa.Value) bool {
	q.ix.work++
	return cc.sources.has(src) && (len(cc.sources.list) == 1 || carried != nil && !q.carriedByMemory(cc, carried)) &&
		q.runsOf(src).alwaysSameRun(q.ix.ctxRunsOf(cc, src))
}

// carriedByMemory reports whether cc, or carried, a value a path carries in
// place of the receiver, is read from memory on the way back to its events.
// A read that sees only one Phi, stored before it on every path, is that Phi
// (see eventIndex.phiOf), and past the store of what the receiver reads, the
// path carries the value stored. Either tells the events of the path, as a
// receiver not read from memory does:
//
//	f.Ctx(context.Background()) // f can be the event e is
//	(&box{e}).v.Msg("x")        // reported: e on the path
func (q *eventQuery) carriedByMemory(cc *eventCtxCall, carried ssa.Value) bool {
	if phi, ok := q.ix.phiOf(carried); ok {
		carried = phi
	}
	return cc.memory || len(q.carriedBy(carried).reads) != 0
}

// byMemory reports whether cc, or the receiver, is read from memory on the
// way back to its events. A Ctx call then counts for each event it can run
// on, and that the receiver can be (see eventQuery.within): the "Events
// stored back" limitation.
func (q *eventQuery) byMemory(cc *eventCtxCall) bool {
	return cc.memory || len(q.reads) != 0
}

// onCarried reports whether cc, a Ctx call, runs on carried, the value a walk
// back carries in place of the receiver, as eventQuery.carriedValue has it,
// and carried is a Phi (see eventIndex.phiOf). Whichever event the Phi is on
// the path, the call sets or replaces its context:
//
//	e := logger.Info().Ctx(ctx)
//	if cond {
//	    e = logger.Warn().Ctx(ctx)
//	}
//	e.Ctx(context.Background()) // runs on the event e is
//	(&box{e}).v.Msg("x")        // reported: e, read back from the box
//
// A path takes an edge of the Phi at the top of its block, so carries the
// edge before it, and the Phi there is the one the call runs on.
func (q *eventQuery) onCarried(cc *eventCtxCall, carried ssa.Value) bool {
	phi, ok := q.ix.phiOf(carried)
	if !ok || len(cc.recv.next) != 1 || cc.recv.read != nil || len(cc.recv.more) != 0 {
		return false
	}
	on, ok := q.ix.phiOf(cc.recv.next[0])
	return ok && on == phi
}

// onCarriedPhi reports whether the receiver of cc is the Phi that carried is
// (see eventQuery.onCarried), or a value of its chain: back through methods
// that return the event they run on (see eventOrigin), and no read from
// memory. Such a method returns its receiver, so the call runs on the event
// of the path. Event.Discard returns nil, so a chain through it is not one:
//
//	e := logger.Info()
//	if cond {
//	    e = logger.Warn()
//	}
//	e.Str("k", "v").Ctx(ctx) // on e, whichever event it is
//	e.Msg("x")               // OK
//
// The receiver may also be another Phi that is the same event, when the two
// Phis have the same root (see eventIndex.rootOf, #448):
//
//	q := e                   // e is a Phi of two events
//	if cond {
//	    q = e.Str("k", "v")
//	}
//	q.Ctx(ctx)               // q is e on every path
//	e.Msg("x")               // OK
//
// When carried's Phi is not its own root, its block must dominate the call.
// The receiver holds the root as it is at the call, and the Phi holds it as
// it was where the Phi last ran, which is the same only when the root cannot
// run again in between. A walk back from a terminator carries a Phi only
// where it dominates. The walk from a defer statement goes on past where the
// Phi dominates, such as out of a branch, or back around a loop where the
// root runs again.
func (q *eventQuery) onCarriedPhi(cc *eventCtxCall, carried ssa.Value) bool {
	phi, ok := q.ix.phiOf(carried)
	if !ok || len(cc.recv.next) != 1 || cc.recv.read != nil || len(cc.recv.more) != 0 {
		return false
	}
	on := eventOrigin(cc.recv.next[0], q.ix.closures)
	if on == phi {
		return true
	}
	onPhi, ok := on.(*ssa.Phi)
	if !ok {
		return false
	}
	root := q.ix.rootOf(phi)
	return root == q.ix.rootOf(onPhi) &&
		(root == phi || phi.Parent() == cc.call.Parent() && phi.Block().Dominates(cc.call.Block()))
}

// rootOf returns the root of phi: the Phi of events that every edge of phi
// is, back through the methods that return the event they run on (see
// eventOrigin), when it is one Phi for every edge, and so on back from that
// Phi. Each run gives phi the event of that Phi where phi takes the edge, so
// it gives phi the event of its root. Otherwise phi is its own root:
//
//	q := e                   // e is a Phi of two events
//	if cond {
//	    q = e.Str("k", "v")
//	}                        // q = Phi(e, e.Str(...)), whose root is e
//	if cond2 {
//	    q = q.Int("n", 1)
//	}                        // Phi(q, q.Int(...)), whose root is e too
//
// A nil edge, or an edge of another event, stops it there.
func (ix *eventIndex) rootOf(phi *ssa.Phi) *ssa.Phi {
	seen := make(map[*ssa.Phi]bool)
	for !seen[phi] {
		seen[phi] = true
		var root *ssa.Phi
		for _, edge := range phi.Edges {
			ix.work++
			on, ok := eventOrigin(edge, ix.closures).(*ssa.Phi)
			if !ok || root != nil && on != root {
				return phi
			}
			root = on
		}
		if root == nil {
			return phi
		}
		phi = root
	}
	return phi
}

// phiOf returns the Phi of events that v is, back through the methods that
// return the event they run on (see eventOrigin), and through reads from
// memory that can see only one value, stored there before the read on every
// path (see eventIndex.storedBefore), as (&box{e}).v sees e. ok is false
// when v is no such Phi, or is nil.
func (ix *eventIndex) phiOf(v ssa.Value) (_ *ssa.Phi, ok bool) {
	seen := make(map[ssa.Value]bool)
	for v != nil && !seen[v] {
		seen[v] = true
		v = eventOrigin(v, ix.closures)
		if phi, isPhi := v.(*ssa.Phi); isPhi {
			return phi, true
		}
		if _, isLoad := ssaflow.AsLoad(v); !isLoad {
			return nil, false
		}
		step := ix.stepOf(v)
		if len(step.next) != 1 || len(step.sources) != 0 || len(step.more) != 0 {
			return nil, false
		}
		if !ix.storedBefore(v, step.next[0], *step.read) {
			return nil, false // The read can see what was there before
		}
		v = step.next[0]
	}
	return nil, false
}

// storedBefore reports whether a store of v where load reads, at read,
// runs before load on every path to it. Otherwise load can see what was there
// before, such as the value stored on the iteration before, in a loop:
//
//	for range n {
//	    b.e.Msg("x")        // e of the iteration before, or nil
//	    b.e = e
//	    e = e2.Ctx(ctx)
//	}
func (ix *eventIndex) storedBefore(load, v ssa.Value, read ssaflow.PlaceKey) bool {
	stored, before := ix.storesOf(load, v, read)
	return stored && before
}

// storedOnlyAfter reports whether v is stored where load reads, at read, by
// a store of the function, and by none that runs before load on every path
// to it. A Phi stored so is, at load, the one of an earlier time it ran, not
// the one a path that goes back from load takes an edge of first.
func (ix *eventIndex) storedOnlyAfter(load, v ssa.Value, read ssaflow.PlaceKey) bool {
	stored, before := ix.storesOf(load, v, read)
	return stored && !before
}

// storesOf reports whether a store of the function stores v at read, where
// load reads, and whether one of them runs before load on every path to it.
func (ix *eventIndex) storesOf(load, v ssa.Value, read ssaflow.PlaceKey) (stored, before bool) {
	at, ok := load.(ssa.Instruction)
	refs := v.Referrers()
	if !ok || refs == nil {
		return false, false
	}
	for _, ref := range *refs {
		ix.work++
		store, ok := ref.(*ssa.Store)
		if !ok || store.Val != v {
			continue
		}
		if addr, _ := ssaflow.PlaceOf(store.Addr); addr.Key() == read {
			stored = true
			before = before || eventRunsBefore(store, at)
		}
	}
	return stored, before
}

// eventRunsBefore reports whether a runs before b on every path to b, both
// in one function.
func eventRunsBefore(a, b ssa.Instruction) bool {
	if a.Block() != b.Block() {
		return a.Block().Dominates(b.Block())
	}
	return slices.Index(a.Block().Instrs, a) < slices.Index(b.Block().Instrs, b)
}

// runsOf returns the runs of src the receiver can hold, or nil when src is
// not made in a loop.
func (q *eventQuery) runsOf(src eventSource) *eventRuns {
	runs, ok := q.runs[src]
	if !ok {
		if origin := q.ix.loopOrigin(src, q.fn); origin != nil {
			if q.graph == nil {
				q.graph = q.ix.runGraphOf(q.recv, q.at)
			}
			runs = q.graph.runsOf(src, origin)
		}
		q.runs[src] = runs
	}
	return runs
}

// hasCtxCallOn reports whether some Ctx call of the function given the
// context in scope runs on src, on a path that carries the receiver.
func (q *eventQuery) hasCtxCallOn(src eventSource) bool {
	carried := q.carriedValue(nil)
	for _, cc := range q.calls.on[src] {
		if q.counts(cc, src, carried) {
			return true
		}
	}
	return false
}

// counts reports whether cc, a Ctx call given the context in scope, runs on
// src on every run that gets to it, on a path that carries carried in place
// of the receiver there: its receiver is src alone and is not nil there, or
// it is the Phi carried is, which is the event of the path (see
// eventQuery.onCarriedPhi).
// A call on a value that can be src, or another event, or nil, may write
// nothing to src (#416). A nil check on the receiver itself rules nil out
// (#447). A call or a receiver read from memory counts when it runs on no
// event the receiver cannot be (see eventQuery.byMemory):
//
//	var e *zerolog.Event
//	if cond {
//	    e = o
//	}
//	e.Ctx(ctx)              // nil when cond is false
//	o.Msg("x")              // reported
//	if e != nil {
//	    e.Ctx(ctx)          // o here
//	    o.Msg("x")          // OK
//	}
func (q *eventQuery) counts(cc *eventCtxCall, src eventSource, carried ssa.Value) bool {
	q.ix.work++
	if !cc.sources.has(src) {
		return false
	}
	switch {
	case len(cc.sources.list) == 1 && !cc.mayNil:
		return true // src alone, which may be one a path picks (see eventPath)
	case q.onCarriedPhi(cc, carried):
		return true
	case q.byMemory(cc):
		return q.within(cc)
	}
	return false
}

// within reports whether cc runs on no event the receiver cannot be. It
// compares the events of each call once.
func (q *eventQuery) within(cc *eventCtxCall) bool {
	within, ok := q.withinOf[cc]
	if !ok {
		within = true
		for _, s := range cc.sources.list {
			q.ix.work++
			if !q.sources.has(s) {
				within = false
				break
			}
		}
		q.withinOf[cc] = within
	}
	return within
}

// ctxRunsBefore reports whether every path that leads to before, and carries
// src, passes a Ctx call on src after src is made, with no Ctx call given a
// fresh context after it. A path that leads back to
// the entry of the function carries src only when the function does not make
// it, as for a parameter. A path carries another event when it takes an edge
// of a Phi, or stores a value, that is not src or has context of its own.
// A path that carries a read from memory, and gets to where src is made
// without passing a store of it there, does not carry src (see
// eventReadNow.onlyRead):
//
//	b := &holder{nil}       // b.e holds nil on the first iteration
//	e := logger.Info()      // not in b.e yet on this path
//	for range n {
//	    if b.e != nil {
//	        b.e.Msg("x")    // OK: the event of the iteration before
//	    }
//	    b.e = e
//	    e.Ctx(ctx)
//	    e = e2.Ctx(ctx)
//	}
//
// A receiver that holds only an earlier run of src, made in a loop, holds an
// event made before the latest run. A path that reaches the latest run goes
// on before it, where a Ctx call on any run of src counts, until the run
// before:
//
//	var last *zerolog.Event
//	for range n {
//	    e := logger.Info()  // the latest run
//	    e.Ctx(ctx)          // on the run before, for the next iteration
//	    if last != nil {
//	        last.Msg("x")   // OK: last holds the run before
//	    }
//	    last = e
//	}
//
// The walk before the latest run goes on with what each path carries there,
// not the receiver, so a path that passed a store of the event, as into a
// box, still carries the value it stored:
//
//	var evs [2]*zerolog.Event
//	for i := range 2 {
//	    evs[i] = logger.Info()
//	}
//	evs[0].Ctx(ctx)
//	(&box{evs[1]}).v.Msg("x") // reported: evs[1], not the box, before the run
func (q *eventQuery) ctxRunsBefore(src eventSource, before ssaflow.WalkPoint, set ssa.Value) bool {
	def := q.defOf(src)
	runs := q.runsOf(src)
	// earlier tells that the walk is before the latest run of src
	earlier := false
	// latest are the paths that reach the latest run, to go on from there
	var latest []ssaflow.WalkFrom[eventPath]
	visit := func(instr ssa.Instruction, p *eventPath) ssaflow.WalkStep {
		q.ix.work++
		switch q.ctxCallOn(instr, p.src, q.carriedValue(p.carried), p.set, earlier) {
		case eventCtxSet:
			return ssaflow.WalkStop // Ctx runs on this path
		case eventCtxFresh:
			return ssaflow.WalkAbort // The last Ctx on this path is given a fresh context
		case eventCtxNone:
		}
		switch {
		case instr == def && (earlier || !runs.onlyEarlier()) && q.carriedBy(p.carried).now.onlyRead:
			q.carrySet(instr, p)
			return ssaflow.WalkOn // Read from where src is not stored on this path
		case instr == def && (earlier || !runs.onlyEarlier()):
			return ssaflow.WalkAbort // src is made on this path, and Ctx does not run after
		case instr == def:
			from := ssaflow.WalkFrom[eventPath]{Point: ssaflow.WalkPointBefore(def, q.ix.positions), State: *p}
			if !slices.Contains(latest, from) {
				latest = append(latest, from)
			}
			return ssaflow.WalkStop // The latest run, after the one the receiver holds
		case q.storesOther(instr, *p, false):
			return ssaflow.WalkStop // Another event is stored on this path
		case q.holdsNone(instr, *p):
			return ssaflow.WalkStop // No event is where it is read from on this path
		}
		q.carryStored(instr, p)
		q.carrySet(instr, p)
		return ssaflow.WalkOn
	}
	atEntry := func() bool { return def != nil }
	edge := func(b *ssa.BasicBlock, i int, p eventPath) (eventPath, bool) {
		return q.pathInto(b, i, p, false)
	}
	start := eventPath{src: src, set: set}
	if !ssaflow.WalkBackIn([]ssaflow.WalkFrom[eventPath]{{Point: before, State: start}}, visit, atEntry, edge) {
		return false
	}
	if len(latest) == 0 {
		return true
	}
	earlier = true
	return ssaflow.WalkBackIn(latest, visit, atEntry, edge)
}

// freshCtxLastBefore reports whether a path that leads to before, and carries
// src, ends with a Ctx call on src given a fresh context: no Ctx call given
// the context in scope runs after it, and no other event is stored. A value
// whose only source is src carries src, even with context of its own, as the
// fresh context replaces that too:
//
//	e := logger.Info().Ctx(ctx)
//	e.Ctx(context.Background())
//	h := &holder{e}         // e, with the context replaced
//	h.e.Msg("x")            // reported
func (q *eventQuery) freshCtxLastBefore(src eventSource, before ssaflow.WalkPoint, set ssa.Value) bool {
	def := q.defOf(src)
	visit := func(instr ssa.Instruction, p *eventPath) ssaflow.WalkStep {
		q.ix.work++
		switch q.ctxCallOn(instr, p.src, q.carriedValue(p.carried), p.set, false) {
		case eventCtxFresh:
			return ssaflow.WalkAbort
		case eventCtxSet:
			return ssaflow.WalkStop
		case eventCtxNone:
		}
		if instr == def || q.storesOther(instr, *p, true) || q.holdsNone(instr, *p) {
			return ssaflow.WalkStop // The context of the chain, of another event, or no event
		}
		q.carryStored(instr, p)
		q.carrySet(instr, p)
		return ssaflow.WalkOn
	}
	edge := func(b *ssa.BasicBlock, i int, p eventPath) (eventPath, bool) {
		return q.pathInto(b, i, p, true)
	}
	return !ssaflow.WalkBackIn([]ssaflow.WalkFrom[eventPath]{{Point: before, State: eventPath{src: src, set: set}}}, visit, nil, edge)
}

// ctxSetAfterDefer reports whether src has context at each return after d, a
// deferred terminator, and before is the point before d. The last Ctx call on
// src on each path from d decides: one given the context in scope, or, with
// none, what src has at d, by the walk back from before with inChain (see
// eventQuery.ctxSetBefore). A path that makes src again, in a loop, has
// another event after, so what src has there holds. The recover block,
// reached after a panic, is not looked at, as it has no path from d.
//
// What src has at d is found for each return, since a Ctx call given a fresh
// context counts on that walk only when it can run before the return (see
// eventQuery.loggedAt). A path that gets to no return counts every one:
//
//	e := logger.With().Ctx(ctx).Logger().Info() // context of its own
//	r := e
//	if c {
//	    w := logger.Warn()
//	    w.Ctx(ctx)
//	    r = w
//	}
//	defer r.Msg("x")        // OK
//	if d {
//	    e.Ctx(context.Background())
//	    e.Ctx(ctx)          // the last Ctx call before this return
//	    return
//	}
//	return                  // no fresh Ctx call runs before this return
//
// The walk carries the receiver while it holds the deferred event, so a fresh
// Ctx call on its Phi counts (see eventQuery.onCarried and
// eventQuery.carriedOn). A Ctx call given the context in scope after d can
// undo a fresh one before d, so the walk back from d starts with it (see
// eventReturnPath.first):
//
//	f.Ctx(context.Background())
//	defer e.Msg("x")        // OK
//	f.Ctx(ctx)
func (q *eventQuery) ctxSetAfterDefer(src eventSource, d *ssa.Defer, before ssaflow.WalkPoint, inChain bool) bool {
	// setAt holds what src has at d, for the walk from each return asked
	// about, and for nil, the walk for a path that gets to no return, with
	// what the walk back from d starts with as eventPath.set
	type walkFrom struct {
		ret   ssa.Instruction
		first ssa.Value
	}
	setAt := make(map[walkFrom]bool)
	setOn := func(p *eventReturnPath, ret ssa.Instruction) bool {
		if p.found != eventCtxNone {
			return p.found == eventCtxSet
		}
		from := walkFrom{ret, p.first}
		set, ok := setAt[from]
		if !ok {
			set = q.loggedAt(ret).ctxSetBefore(src, before, p.first, inChain)
			setAt[from] = set
		}
		return set
	}
	def := q.defOf(src)
	end := func(set bool) ssaflow.WalkStep {
		if set {
			return ssaflow.WalkStop
		}
		return ssaflow.WalkAbort
	}
	returned := false
	visit := func(instr ssa.Instruction, p *eventReturnPath) ssaflow.WalkStep {
		q.ix.work++
		if instr == def {
			return end(setOn(p, nil)) // The event is made again, so a Ctx call after is on another one
		}
		q.carryFound(instr, src, p)
		if set := q.valueAt(instr, false); set != nil && !p.seen {
			p.seen = true
			if !q.madeAfter(d, set) {
				p.first = set
			}
		}
		if _, ok := instr.(*ssa.Return); ok {
			returned = true
			return end(setOn(p, instr))
		}
		return ssaflow.WalkOn
	}
	edge := func(b *ssa.BasicBlock, i int, p eventReturnPath) eventReturnPath {
		return q.carriedOn(b, i, src, p)
	}
	start := eventReturnPath{carried: q.carriedValue(nil)}
	if !ssaflow.WalkFwdIn(ssaflow.WalkPointAfter(d, q.ix.positions), start, visit, edge) {
		return false
	}
	// With no return after d, no path ends the walk: what src has at d
	// decides, unless a Ctx call can set it
	return returned || q.hasCtxCallOn(src) || setOn(&start, nil)
}

// madeAfter reports whether v is made where a path from d can get to, so
// that v after d may be another value than at d.
func (q *eventQuery) madeAfter(d ssa.Instruction, v ssa.Value) bool {
	instr, ok := v.(ssa.Instruction)
	return ok && q.ix.positions.Reaches(d, instr)
}

// carryFound has the path p, going on past instr, take the Ctx call at instr
// on src as the last one, or undo the last one, given a fresh context, with
// a call on the same value given the context in scope (see
// eventCtxCall.undoneBy). The first such call after it decides, as on the
// walk back.
func (q *eventQuery) carryFound(instr ssa.Instruction, src eventSource, p *eventReturnPath) {
	if v, ok := instr.(ssa.Value); ok && v == p.undo {
		p.undo = nil // Made again, so a call after is on another event
	}
	switch found := q.ctxCallOn(instr, src, p.carried, nil, false); found {
	case eventCtxFresh:
		undo := q.valueAt(instr, true)
		if undo == nil || undo != p.undo {
			p.before = p.found // Not a second fresh call on undo, which a call on it undoes too
		}
		p.found, p.undo = found, undo
	case eventCtxSet:
		p.found, p.undo = found, nil
	default:
		if set := q.valueAt(instr, false); set != nil {
			if set == p.undo {
				p.found = p.before
			}
			p.undo = nil
		}
	}
}

// carriedOn returns the path p goes on as into b from its i-th predecessor.
// The receiver's Phi holds the deferred event until b runs it again with
// another event. In a loop, the Phi then holds the event of the next
// iteration, and the path goes on without it:
//
//	e := logger.Info().Ctx(ctx)
//	for i := range n {
//	    if i == 0 {
//	        defer e.Msg("x")            // silent: Info has context at the return
//	    } else {
//	        e.Ctx(context.Background()) // on the Warn event of the iteration before
//	    }
//	    e = logger.Warn().Ctx(ctx)
//	}
//
// The Phi is still the deferred event when its edge is the receiver, a Phi
// that took the receiver on the path (p.via), or src alone, made once in the
// function (see eventQuery.sameEventOn):
//
//	e := logger.Info().Ctx(ctx)
//	for i := range n {
//	    if i == 0 {
//	        defer e.Msg("x")
//	    }
//	    if cond {
//	        e = logger.Warn().Ctx(ctx)
//	    }                               // p.via: e is still Info without cond
//	}
//	e.Ctx(context.Background())         // reported: on Info
func (q *eventQuery) carriedOn(b *ssa.BasicBlock, i int, src eventSource, p eventReturnPath) eventReturnPath {
	phi, ok := q.ix.phiOf(p.carried)
	if !ok {
		return p // Not a Phi, so no block runs it again
	}
	// holds reports whether v is the deferred event on the path
	holds := func(v ssa.Value) bool {
		on, ok := q.ix.phiOf(v)
		return ok && (on == phi || on == p.via)
	}
	via := p.via
	if via != nil && via.Block() == b {
		via = nil
	}
	for _, instr := range b.Instrs {
		next, ok := instr.(*ssa.Phi)
		if !ok {
			break
		}
		q.ix.work++
		if next != phi && holds(next.Edges[i]) {
			via = next
		}
	}
	if phi.Block() == b && !holds(phi.Edges[i]) && !q.sameEventOn(phi.Edges[i], src) {
		p.carried, p.via = nil, nil
		return p // The Phi holds another event from here
	}
	if via != nil && !q.ix.viaKept(via)[b] {
		via = nil // No path from b looks at via, so the paths are one
	}
	p.via = via
	return p
}

// viaKept returns the blocks at whose top via, as eventReturnPath.via, can
// still change a path: a path from there takes an edge of a Phi that is via
// (see eventIndex.phiOf) before it runs via again. Elsewhere, a path with via
// goes on as one without it, so the walk of eventQuery.ctxSetAfterDefer
// takes the two as one. Otherwise each path that keeps a Phi of a loop
// walks the rest of the loop again:
//
//	for range n {
//	    defer e.Msg("x")
//	    if cond {
//	        e = logger.Warn().Ctx(ctx)
//	    }               // a Phi of e, which only the next one looks at
//	    if cond {
//	        e = logger.Warn().Ctx(ctx)
//	    }               // so a path past here that keeps it is one without
//	}
func (ix *eventIndex) viaKept(via *ssa.Phi) map[*ssa.BasicBlock]bool {
	if kept, ok := ix.kept[via]; ok {
		return kept
	}
	kept := make(map[*ssa.BasicBlock]bool)
	queue := slices.Clone(ix.phiEdgesOf(via.Parent())[via])
	for len(queue) > 0 {
		b := queue[len(queue)-1]
		queue = queue[:len(queue)-1]
		if kept[b] {
			continue
		}
		kept[b] = true
		if b == via.Block() {
			continue // A path into b runs via again
		}
		for _, pred := range b.Preds {
			ix.work++
			queue = append(queue, pred)
		}
	}
	ix.kept[via] = kept
	return kept
}

// phiEdgesOf returns, for each Phi of fn that an edge of a Phi of fn is (see
// eventIndex.phiOf), the predecessors those edges come from.
func (ix *eventIndex) phiEdgesOf(fn *ssa.Function) map[*ssa.Phi][]*ssa.BasicBlock {
	if edges, ok := ix.edgesOf[fn]; ok {
		return edges
	}
	edges := make(map[*ssa.Phi][]*ssa.BasicBlock)
	for _, b := range fn.Blocks {
		for _, instr := range b.Instrs {
			next, ok := instr.(*ssa.Phi)
			if !ok {
				break
			}
			for i, edge := range next.Edges {
				ix.work++
				if on, ok := ix.phiOf(edge); ok {
					edges[on] = append(edges[on], b.Preds[i])
				}
			}
		}
	}
	ix.edgesOf[fn] = edges
	return edges
}

// sameEventOn reports whether v is src alone, and src is made at most once in
// a run of the function: a parameter, or made where no loop runs it again. A
// path that carries src's deferred event, and has not passed where src is
// made, then has that event in v.
func (q *eventQuery) sameEventOn(v ssa.Value, src eventSource) bool {
	sources := q.ix.sourcesOf(v)
	return src.v != nil && len(sources.list) == 1 && sources.has(src) && q.ix.loopOrigin(src, q.fn) == nil
}

// defOf returns the instruction of the function that makes src, or nil when
// the function is given it: a parameter, a free variable, an event made in
// another function, or one it cannot tell.
func (q *eventQuery) defOf(src eventSource) ssa.Instruction {
	if instr, ok := src.v.(ssa.Instruction); ok && instr.Parent() == q.fn {
		return instr
	}
	return nil
}

// storesOther reports whether instr stores, where the value a path carries
// is read from there (see eventIndex.readNowOf), a value it is read through, which is another event than src,
// or has context of its own:
//
//	e := logger.Info()
//	e.Ctx(ctx)                      // in place, on the first iteration
//	for range n {
//	    e.Msg("x")
//	    e = logger.Warn().Ctx(ctx)  // of its own, on the later ones
//	}
//
// src is the event the path p carries, and the value it carries in place of
// the receiver tells where that is read from. For a path that picked src at
// a Phi of pointers (see eventQuery.sourcePicked), the place it is at is
// where it is read from. With fresh, a value whose only source is src is not
// another event (see eventQuery.isOther).
func (q *eventQuery) storesOther(instr ssa.Instruction, p eventPath, fresh bool) bool {
	store, ok := instr.(*ssa.Store)
	if !ok {
		return false
	}
	at, _ := ssaflow.PlaceOf(store.Addr)
	if p.picked {
		key, _ := q.ix.places.KeyOf(at)
		return key == p.src.at && q.isOther(store.Val, p.src, fresh)
	}
	key := at.Key()
	return q.values[store.Val] && q.reads[key] && q.carriedBy(p.carried).now.reads[key] && q.isOther(store.Val, p.src, fresh)
}

// holdsNone reports whether, at instr, where the value the path p carries is
// read from there (see eventIndex.readNowOf) holds no event: instr stores nil there, or is the Alloc it is
// in, whose zero value is nil. That is known for a field of an Alloc that
// only the stores the walk sees write to (see eventOnlyFieldsOf). A path that
// picked its event at a Phi of pointers (see eventQuery.sourcePicked) is
// left out.
func (q *eventQuery) holdsNone(instr ssa.Instruction, p eventPath) bool {
	if p.picked {
		return false
	}
	reads := q.carriedBy(p.carried).now.reads
	switch in := instr.(type) {
	case *ssa.Store:
		at, _ := ssaflow.PlaceOf(in.Addr)
		key := at.Key()
		return reads[key] && ssaflow.IsNilConst(in.Val) && eventOnlyFieldsOf(key.Root())
	case *ssa.Alloc:
		for key := range reads {
			q.ix.work++
			if key.Root() == in {
				return eventOnlyFieldsOf(in)
			}
		}
	}
	return false
}

// carryStored has the path p carry the value instr stores, when it stores,
// where the value p carries is read from there (see eventIndex.readNowOf), a
// value that is read through. That
// is what the read sees on the path, so it is what the path carries before
// the store, the event of the iteration before in a loop:
//
//	b := &holder{nil}       // b.e holds nil on the first iteration
//	for range n {
//	    if b.e != nil {
//	        b.e.Msg("x")    // OK: the event of the iteration before
//	    }
//	    b.e = e             // from here back, the path carries e
//	    e.Ctx(ctx)
//	    e = e2.Ctx(ctx)
//	}
//
// A store of another event ends the path instead (see storesOther). A path
// that picked its event at a Phi of pointers is left as it is.
func (q *eventQuery) carryStored(instr ssa.Instruction, p *eventPath) {
	store, ok := instr.(*ssa.Store)
	if !ok || p.picked {
		return
	}
	by := q.carriedBy(p.carried)
	if at, _ := ssaflow.PlaceOf(store.Addr); by.now.reads[at.Key()] && by.values[store.Val] {
		p.carried = store.Val
	}
}

// eventOnlyFieldsOf reports whether v is an Alloc whose fields are only
// loaded and stored to, one at a time, and that is used for nothing else.
// What one of its fields holds is then what the last store to it on a path
// stores, or its zero value.
func eventOnlyFieldsOf(v ssa.Value) bool {
	alloc, ok := v.(*ssa.Alloc)
	if !ok {
		return false
	}
	for _, ref := range *alloc.Referrers() {
		field, ok := ref.(*ssa.FieldAddr)
		if !ok || slices.ContainsFunc(*field.Referrers(), func(use ssa.Instruction) bool { return !eventAccessesOnly(use, field) }) {
			return false
		}
	}
	return true
}

// eventAccessesOnly reports whether use loads from addr, or stores to it, and
// does nothing else with it.
func eventAccessesOnly(use ssa.Instruction, addr ssa.Value) bool {
	store, isStore := use.(*ssa.Store)
	_, isLoad := use.(*ssa.UnOp) // A load, for an address
	return isLoad || isStore && store.Addr == addr
}

// carriedInto returns the value that a path carries in place of the
// receiver as it goes on from the top of b into its i-th predecessor, when it
// carries carried at the top of b, or nil for the receiver. A value is taken
// back through the methods that return the event they run on (see
// eventOrigin), and through reads from memory that see only one value (see
// eventIndex.phiOf), and a Phi of b takes the path to its edge there. What is
// read from memory before it is what the edge is read through:
//
//	e := (&box{logger.Info()}).v.Ctx(ctx)
//	if cond {
//	    e = e2          // e2 on this path, not read from the box
//	}
//	(&box{e}).v.Msg("x")
//
// Any other value is carried on as it is.
func (q *eventQuery) carriedInto(b *ssa.BasicBlock, i int, carried ssa.Value) ssa.Value {
	if phi, ok := q.ix.phiOf(q.carriedValue(carried)); ok && phi.Block() == b {
		return phi.Edges[i]
	}
	return carried
}

// carriedValue returns carried, a value a path carries, or for nil, the
// receiver, when it is one value, not read from memory. Otherwise it is nil.
func (q *eventQuery) carriedValue(carried ssa.Value) ssa.Value {
	if carried == nil && len(q.recv.next) == 1 && q.recv.read == nil && len(q.recv.more) == 0 {
		return q.recv.next[0]
	}
	return carried
}

// carriedBy returns what v, a value a path carries, is read through, which it
// finds once. A nil v is the receiver, read through q.values and q.reads.
func (q *eventQuery) carriedBy(v ssa.Value) eventCarried {
	if v == nil {
		return eventCarried{values: q.values, reads: q.reads, picks: q.picks, current: q.current, now: q.now}
	}
	if by, ok := q.ix.carried[v]; ok {
		return by
	}
	by := eventCarried{values: make(map[ssa.Value]bool), reads: make(map[ssaflow.PlaceKey]bool)}
	q.ix.expand(eventStep{next: []ssa.Value{v}}, by.values, by.reads)
	by.picks = q.ix.picksIn(by.values)
	by.current = q.ix.currentIn(eventStep{next: []ssa.Value{v}})
	by.now = q.ix.readNowOf(v, eventStep{next: []ssa.Value{v}}, by.reads)
	q.ix.carried[v] = by
	return by
}

// pathInto returns the path p goes on as from the top of b into its i-th
// predecessor, and whether it goes on: the edge carries the event of the path
// (see eventQuery.edgeCarries and eventQuery.sourcePicked). fresh is as for
// edgeCarries.
func (q *eventQuery) pathInto(b *ssa.BasicBlock, i int, p eventPath, fresh bool) (eventPath, bool) {
	if !q.edgeCarries(b, i, p.src, p.carried, fresh) {
		return p, false
	}
	src, ok := q.sourcePicked(b, i, p.src, p.carried)
	return eventPath{carried: q.carriedInto(b, i, p.carried), src: src, picked: p.picked || src != p.src, set: p.set}, ok
}

// sourcePicked returns the event that a path carries into the i-th
// predecessor of b, when it carries src, and carried in place of the
// receiver, at the top of b. ok is false when the path does not carry src
// there. A load that carried is read through, through a Phi of pointers of b,
// reads another place on each edge. A path that takes an edge carries src
// only when the place the edge reads can hold it:
//
//	h := &holder{logger.Info().Ctx(ctx)} // edge t1: t1.e holds this event
//	if cond {
//	    q.e.Ctx(ctx)                     // the caller's event at q.e
//	    h = q                            // edge q
//	}
//	h.e.Msg("x")                         // OK
//
// The event the function cannot tell at the place the load reads is, on the
// path, the one at the place the edge reads, so a Ctx call on q.e counts for
// it there. A load that src is not one of the events of is left out.
func (q *eventQuery) sourcePicked(b *ssa.BasicBlock, i int, src eventSource, carried ssa.Value) (_ eventSource, ok bool) {
	picked := src
	for _, pk := range q.carriedBy(carried).picks {
		if pk.phi.Block() != b || !q.ix.sourcesOf(pk.load).has(src) {
			continue
		}
		sources, ok := q.ix.pickedSources(pk, i)
		switch {
		case !ok:
			continue // Not known on the edge, which carries src as it is
		case src.v == nil && src.at == pk.unknown:
			key, _ := q.ix.places.KeyOf(pk.at.PickedAt(i))
			at := eventSource{at: key}
			if !sources.has(at) || picked != src && picked != at {
				return src, false
			}
			picked = at
		case !sources.has(src):
			return src, false
		}
	}
	return picked, true
}

// edgeCarries reports whether a path that reaches the top of b, carrying
// carried there, goes on into its i-th predecessor carrying src: no Phi of b
// that carried is read through takes nil there, or another event than src, or
// one with context of its own. With fresh, a value whose only source is src
// carries it (see eventQuery.isOther).
//
// A Phi that the receiver is read through, but carried is not, takes no part,
// nor does one read from memory that is stored there only after the read
// (see eventIndex.currentIn).
// A path that has taken another edge of it before carries that edge's event
// on, as around a loop:
//
//	e := logger.Info().Ctx(ctx)
//	for range n {
//	    e.Msg("x")          // reported: e2 on the later iterations
//	    e = e2
//	}
//
// A carried value that is one value, not read from memory, is the event of
// the Phi it is (see eventIndex.phiOf), and of no other: a Phi of b that an
// edge of that Phi leads back to gets its value on this run after carried
// does, in a loop, so its edges say nothing of carried (#423):
//
//	e := o
//	for cond {
//	    var g *zerolog.Event
//	    if c1 {
//	        o.Ctx(ctx)
//	        g = e
//	    }
//	    e.Msg("x")          // reported: phi [o, g], and g is phi [e, nil]
//	    e = g
//	}
func (q *eventQuery) edgeCarries(b *ssa.BasicBlock, i int, src eventSource, carried ssa.Value, fresh bool) bool {
	values := q.phisOf(carried)
	for _, instr := range b.Instrs {
		phi, ok := instr.(*ssa.Phi)
		if !ok {
			break
		}
		q.ix.work++
		if !values[phi] {
			continue
		}
		if edge := phi.Edges[i]; ssaflow.IsNilConst(edge) || q.isOther(edge, src, fresh) {
			return false
		}
	}
	return true
}

// phisOf returns the values whose Phis decide the edges a path takes while it
// carries carried, as eventQuery.edgeCarries has them: the Phi carried is, for
// a carried value that is one value with no read from memory on its way back
// to its events, and otherwise what eventIndex.currentIn finds.
func (q *eventQuery) phisOf(carried ssa.Value) map[ssa.Value]bool {
	v := q.carriedValue(carried)
	if v == nil || len(q.carriedBy(carried).reads) != 0 {
		return q.carriedBy(carried).current
	}
	if phi, ok := q.ix.phiOf(v); ok {
		return map[ssa.Value]bool{phi: true}
	}
	return nil
}

// isOther reports whether v, a value the receiver is read through, is another
// event than src, or has context of its own. A value that leads back to
// itself, as an update in a loop does, can be any of them.
//
// Context of its own counts only when no Ctx call given a fresh context can
// run on src: one before the edge, on the path, replaces that context (#414):
//
//	e1 := e0.Ctx(ctx)       // context of its own
//	if cond {
//	    e1.Ctx(context.Background())
//	    r = e1              // the walk goes on back from here
//	} else {
//	    e0.Ctx(ctx)
//	    r = e0
//	}
//	r.Msg("x")              // reported
//
// With fresh, for a walk back to a Ctx call given a fresh context, a value
// whose only source is src is src, even with context of its own: a fresh
// Ctx call on src replaces that context too. So is a Phi of events that can
// be src (see eventIndex.phiOf), as a path that carries it takes each edge
// of it, which tells on its own (see eventQuery.edgeCarries):
//
//	e := logger.Info().Ctx(ctx)
//	if cond {
//	    e = logger.Warn().Ctx(ctx)
//	}
//	e.Ctx(context.Background())
//	h := &box{e}            // e, with the context replaced
//	h.v.Msg("x")            // reported
func (q *eventQuery) isOther(v ssa.Value, src eventSource, fresh bool) bool {
	q.ix.work++
	sources := q.ix.sourcesOf(v)
	if fresh && sources.has(src) {
		if _, isPhi := q.ix.phiOf(v); isPhi || len(sources.list) == 1 {
			return false
		}
	}
	return (len(sources.list) > 0 && !sources.has(src)) || q.hasCtx(v) && !q.freshCallCanRunOn(src)
}

// freshCallCanRunOn reports whether a Ctx call of the function given a fresh
// context can run on src before q.logAt, where the event is logged, which it
// finds once for each src. One that cannot get there, in a branch that
// returns, or after the terminator, does not replace the context the event
// has there (#446):
//
//	e := logger.With().Ctx(ctx).Logger().Info() // context of its own
//	if d {
//	    e.Ctx(context.Background()).Msg("y")
//	    return
//	}
//	r := e
//	if c {
//	    w := logger.Warn()
//	    w.Ctx(ctx)
//	    r = w
//	}
//	r.Msg("x")              // OK
func (q *eventQuery) freshCallCanRunOn(src eventSource) bool {
	if !q.calls.fresh {
		return false
	}
	can, ok := q.freshCan[src]
	if !ok {
		for instr, ccs := range q.calls.at {
			for _, cc := range ccs {
				q.ix.work++
				can = can || cc.fresh && cc.sources.has(src) && q.runsBeforeLog(instr)
			}
		}
		q.freshCan[src] = can
	}
	return can
}

// runsBeforeLog reports whether instr can run before q.logAt, where the event
// is logged. With no logAt, every instruction can.
func (q *eventQuery) runsBeforeLog(instr ssa.Instruction) bool {
	return q.logAt == nil || q.ix.positions.Reaches(instr, q.logAt)
}

// ctxCallsIn returns the calls of Event.Ctx in fn, with the events each runs
// on. A Ctx call given a fresh context.Background() or TODO() does not set
// the context; it replaces the one the event had. The Ctx calls given a
// context that is not fresh that a func literal called in place runs are
// among them, at each call of it (see addClosureCtxCalls).
func (ix *eventIndex) ctxCallsIn(fn *ssa.Function) *eventCtxCalls {
	if calls, ok := ix.ctxCalls[fn]; ok {
		return calls
	}
	calls := &eventCtxCalls{
		at: make(map[ssa.Instruction][]*eventCtxCall),
		on: make(map[eventSource][]*eventCtxCall),
	}
	for instr := range ssaflow.InstrsIn(fn) {
		switch in := instr.(type) {
		case *ssa.Call:
			if cc, ok := ix.ctxCallOf(in); ok {
				calls.add(in, cc)
			}
		case *ssa.MakeClosure:
			ix.addClosureCtxCalls(calls, in)
		}
	}
	ix.ctxCalls[fn] = calls
	return calls
}

// ctxCallOf returns call as a Ctx call, when it is a call of Event.Ctx.
func (ix *eventIndex) ctxCallOf(call *ssa.Call) (*eventCtxCall, bool) {
	c, ok := calleeOf(&call.Call, ix.closures)
	if !ok || c.Recv == nil || c.api.Kind != zerologapi.KindSource || c.api.Recv != zerologapi.TypeEvent {
		return nil, false
	}
	args := call.Call.Args
	fresh := len(args) > 0 && isFreshContext(args[len(args)-1], ix.positions, ix.closures)
	recv := ix.calleeStep(c, call)
	reads := make(map[ssaflow.PlaceKey]bool)
	sources := ix.expand(recv, make(map[ssa.Value]bool), reads)
	mayNil := ix.mayNil(recv)
	nilChecked := mayNil && c.Embedded == nil && ssaflow.NonNilAt(c.Recv, call)
	var value ssa.Value
	if c.Embedded == nil {
		value = c.Recv
	}
	return &eventCtxCall{
		call: call, sources: sources, fresh: fresh, recv: recv, value: value,
		mayNil: mayNil && !nilChecked, nilChecked: nilChecked, memory: len(reads) != 0,
	}, true
}

// mayNil reports whether a value with the step start back from it can be nil
// on some run: a value it is the same event as is nil, a Phi with a nil edge,
// or a read that can see nil stored (see eventStep.nilable).
func (ix *eventIndex) mayNil(start eventStep) bool {
	values := make(map[ssa.Value]bool)
	var walk func(step eventStep) bool
	walk = func(step eventStep) bool {
		ix.work++
		if step.nilable {
			return true
		}
		for _, next := range step.next {
			if !values[next] {
				values[next] = true
				if walk(ix.stepOf(next)) {
					return true
				}
			}
		}
		return slices.ContainsFunc(step.more, walk)
	}
	return walk(start)
}

// addClosureCtxCalls adds to calls the Ctx calls given a context that is not
// fresh that the func literal of mc runs on every run, at each call of mc
// where it is made, as for an IIFE. Such a call runs the func literal there,
// and the Ctx calls with it:
//
//	e := logger.Info()
//	func() { e.Ctx(ctx) }() // runs Ctx on e here
//	e.Msg("x")              // OK
//
// The Ctx calls on the same events run on every run when every path from the
// entry of the func literal to a return passes one of them (see
// eventIndex.runsOnEveryReturn). The events each runs on are what it reads
// there, as for any Ctx call. A go or defer statement runs the func literal at
// another time, and is not one of the calls.
func (ix *eventIndex) addClosureCtxCalls(calls *eventCtxCalls, mc *ssa.MakeClosure) {
	fn := mc.Fn.(*ssa.Function) // Always a function, a func literal or a wrapper
	if fn.Parent() == nil {
		return // A wrapper, such as a method value, passes on what it is given
	}
	sites := ssaflow.CallsOfClosure(mc)
	if len(sites) == 0 {
		return
	}
	inner := ix.ctxCallsIn(fn)
	var set []*eventCtxCall
	for instr := range ssaflow.InstrsIn(fn) {
		for _, cc := range inner.at[instr] {
			if !cc.fresh {
				set = append(set, cc)
			}
		}
	}
	for _, cc := range set {
		if !ix.runsOnEveryReturn(cc, set, fn) {
			continue
		}
		for _, site := range sites {
			recv := ix.recvAtRun(cc, mc, site)
			calls.add(site, &eventCtxCall{
				call: site, sources: ix.sourcesAtRun(cc.sources, mc, site), recv: recv, inner: cc,
				// A call in a func literal reads what it captures
				mayNil: cc.mayNil || ix.mayNil(recv), memory: true,
			})
		}
	}
}

// sourcesAtRun returns sources, the events a Ctx call in the func literal of
// mc runs on, as the function that makes mc has them where site runs it. An
// event the closure cannot tell, at a place it reads through a pointer it
// loads from a variable it captures, is the one at the same place through the
// variable bound there (see MatchedPlaces.KeyAtRun):
//
//	func(ctx context.Context, h *holder) {
//	    func() { h.e.Ctx(ctx) }() // the caller's event at h.e, read in the closure
//	    h.e.Msg("x")              // the same event, read here
//	}
func (ix *eventIndex) sourcesAtRun(sources *eventSources, mc *ssa.MakeClosure, site ssa.Instruction) *eventSources {
	mapped := &eventSources{}
	for _, src := range sources.list {
		if src.v == nil {
			if at, ok := ix.places.KeyAtRun(src.at, mc, site); ok {
				src.at = at
			}
		}
		mapped.add(src)
	}
	return mapped
}

// recvAtRun returns the step back from the receiver of cc, a Ctx call in the
// func literal of mc, as the function that makes mc has it where site runs
// it. A receiver read from a variable the func literal captures is read from
// the variable bound there, as site runs (see ssaflow.MatchPlaceAtRun), so that
// eventRunGraph sees the stores to it, which tell the run it holds of an
// event made in a loop:
//
//	var last *zerolog.Event
//	for range n {
//	    e := logger.Info()
//	    if last != nil {
//	        func() { last.Ctx(ctx) }() // last, read at the call: an earlier run
//	        last.Msg("x")              // OK
//	    }
//	    last = e
//	}
//
// The receiver is looked for in the func literal the Ctx call is written in,
// which may be nested in that of mc, through the values of it that hold what
// it reads there, as (&box{last}).v does (see eventIndex.capturedRecv). Any
// other receiver keeps the step back the func literal has.
func (ix *eventIndex) recvAtRun(cc *eventCtxCall, mc *ssa.MakeClosure, site ssa.Instruction) eventStep {
	written := cc
	for written.inner != nil {
		written = written.inner
	}
	at, ok := ix.capturedRecv(written.recv, mc)
	var sources iter.Seq[ssaflow.Resolved]
	if ok {
		sources, ok = ix.resolver().ResolveAt(at, site)
	}
	if !ok {
		return cc.recv
	}
	return ix.resolvedStep(sources, at)
}

// capturedRecv returns the place, in the function that makes mc, of the read
// from a variable that a func literal captures that recv, the step back from
// the receiver of a Ctx call in it, is the same event as (see
// ssaflow.MatchPlaceAtRun): the receiver itself, or what a read of memory in
// the func literal sees, when that is one value, back to such a read:
//
//	func() { (&box{last}).v.Ctx(ctx) }() // *last, stored in the box
//
// ok is false when the receiver is not one such value.
func (ix *eventIndex) capturedRecv(recv eventStep, mc *ssa.MakeClosure) (_ ssaflow.Place, ok bool) {
	seen := make(map[ssa.Value]bool)
	for len(recv.next) == 1 && len(recv.sources) == 0 && len(recv.more) == 0 {
		load, isLoad := ssaflow.AsLoad(eventOrigin(recv.next[0], ix.closures))
		if !isLoad || seen[load] {
			return ssaflow.Place{}, false
		}
		if at, ok := ssaflow.MatchPlaceAtRun(load, mc); ok {
			return at, true
		}
		seen[load] = true
		recv = ix.stepOf(load)
	}
	return ssaflow.Place{}, false
}

// runsOnEveryReturn reports whether cc, or another call of set on the same
// events, runs on every path from the entry of fn to a return:
//
//	func() {
//	    if cond {
//	        e.Ctx(ctx)
//	    } else {
//	        e.Ctx(ctx)      // one of the two runs on every path
//	    }
//	}()
//
// The recover block, reached after a panic, is not looked at.
func (ix *eventIndex) runsOnEveryReturn(cc *eventCtxCall, set []*eventCtxCall, fn *ssa.Function) bool {
	passed := make(map[*ssa.BasicBlock]bool)
	for _, other := range set {
		if ix.sameAtRuns(other.sources, cc.sources, fn) {
			passed[other.call.Block()] = true
		}
	}
	queue := []*ssa.BasicBlock{fn.Blocks[0]}
	seen := map[*ssa.BasicBlock]bool{fn.Blocks[0]: true}
	flow := ssaflow.LiveFlowOf(fn)
	for len(queue) > 0 {
		b := queue[len(queue)-1]
		queue = queue[:len(queue)-1]
		if passed[b] {
			continue // A Ctx call runs on this path
		}
		if _, isReturn := b.Instrs[len(b.Instrs)-1].(*ssa.Return); isReturn {
			return false
		}
		for _, succ := range flow.Succs(b) {
			if !seen[succ] {
				seen[succ] = true
				queue = append(queue, succ)
			}
		}
	}
	return true
}

// sameAtRuns reports whether s and o, the events two Ctx calls of fn run on,
// are the same set. An event the function cannot tell, at a place that two
// func literals nested in fn read through the same variable of fn, is the
// same one in both (see ssaflow.MatchedPlaces.SameAtRuns):
//
//	func() {
//	    if cond {
//	        func() { p.e.Ctx(ctx) }()
//	    } else {
//	        func() { p.e.Ctx(ctx) }() // the same event at p.e
//	    }
//	}()
func (ix *eventIndex) sameAtRuns(s, o *eventSources, fn *ssa.Function) bool {
	if len(s.list) != len(o.list) {
		return false
	}
	for _, src := range s.list {
		if !o.has(src) && !slices.ContainsFunc(o.list, func(other eventSource) bool {
			return src.v == nil && other.v == nil && ix.places.SameAtRuns(src.at, other.at, fn)
		}) {
			return false
		}
	}
	return true
}

// add adds cc, which runs at instr.
func (calls *eventCtxCalls) add(instr ssa.Instruction, cc *eventCtxCall) {
	calls.at[instr] = append(calls.at[instr], cc)
	if cc.fresh {
		calls.fresh = true
		return
	}
	for _, src := range cc.sources.list {
		calls.on[src] = append(calls.on[src], cc)
	}
}

// sourcesOf returns the events v can be, which it finds once.
func (ix *eventIndex) sourcesOf(v ssa.Value) *eventSources {
	if sources, ok := ix.sources[v]; ok {
		return sources
	}
	sources := ix.expand(eventStep{next: []ssa.Value{v}}, make(map[ssa.Value]bool), nil)
	ix.sources[v] = sources
	return sources
}

// picksIn returns the loads of values through a Phi of pointers.
func (ix *eventIndex) picksIn(values map[ssa.Value]bool) []eventPick {
	var picks []eventPick
	for v := range values {
		load, ok := ssaflow.AsLoad(v)
		if !ok {
			continue
		}
		at, _ := ssaflow.PlaceOf(load.X)
		if phi, ok := at.PickedBy(); ok {
			unknown, _ := ix.places.KeyOf(at)
			picks = append(picks, eventPick{load: load, phi: phi, at: at, unknown: unknown})
		}
	}
	return picks
}

// pickedSources returns the events that the load of pk can be on a path
// that takes the i-th edge of its Phi, which it finds once: those at the
// place the edge reads, on any path to the load. An edge that is nil has
// none. ok is false when they cannot be told.
func (ix *eventIndex) pickedSources(pk eventPick, i int) (_ *eventSources, ok bool) {
	key := eventPicked{load: pk.load, edge: i}
	if sources, ok := ix.picked[key]; ok {
		return sources, sources != nil
	}
	var sources *eventSources
	if ssaflow.IsNilConst(pk.phi.Edges[i]) {
		sources = &eventSources{}
	} else if found, ok := ix.resolver().ResolveAt(pk.at.PickedAt(i), pk.load); ok {
		sources = ix.expand(ix.resolvedStep(found, pk.at.PickedAt(i)), make(map[ssa.Value]bool), nil)
	}
	ix.picked[key] = sources
	return sources, sources != nil
}

// expand returns the events that start can be, adding to values each value
// it is the same event as on the way, and to reads, when not nil, each place
// it is read from. A value already in values adds nothing, so a cycle ends.
func (ix *eventIndex) expand(start eventStep, values map[ssa.Value]bool, reads map[ssaflow.PlaceKey]bool) *eventSources {
	sources := &eventSources{}
	add := func(step eventStep) {
		ix.work += 1 + len(step.sources)
		for _, src := range step.sources {
			sources.add(src)
		}
		if step.read != nil && reads != nil {
			reads[*step.read] = true
		}
	}
	var visit func(v ssa.Value)
	var walk func(step eventStep)
	visit = func(v ssa.Value) {
		if values[v] {
			return
		}
		values[v] = true
		walk(ix.stepOf(v))
	}
	walk = func(step eventStep) {
		add(step)
		for _, next := range step.next {
			visit(next)
		}
		for _, m := range step.more {
			walk(m)
		}
	}
	walk(start)
	return sources
}

// currentIn returns the values that start is the same event as, as expand
// finds them, but for those a read from memory sees that are stored there
// only after the read (see eventIndex.storedOnlyAfter), and those found back
// from them. A path that goes back from the read to a Phi stored so has not
// passed the store yet, so the Phi there is not the one the read sees; the
// path carries the value stored once it passes the store (see
// eventQuery.holdsNone).
func (ix *eventIndex) currentIn(start eventStep) map[ssa.Value]bool {
	values := make(map[ssa.Value]bool)
	var visit func(v ssa.Value)
	var walk func(step eventStep, load ssa.Value)
	visit = func(v ssa.Value) {
		if values[v] {
			return
		}
		values[v] = true
		walk(ix.stepOf(v), v)
	}
	walk = func(step eventStep, load ssa.Value) {
		ix.work++
		for _, next := range step.next {
			if step.read == nil || !ix.storedOnlyAfter(load, next, *step.read) {
				visit(next)
			}
		}
		for _, m := range step.more {
			walk(m, nil)
		}
	}
	walk(start, nil)
	return values
}

// readNowOf returns where v, a value a path carries, with the step start
// back from it, is read from on a path that has not passed a store there.
// That is the place of the read v is, back through the methods that return
// the event they run on, and none for an event v is made as, or for a Phi
// the path takes an edge of (see eventQuery.carriedInto). The places that
// what is stored there, or what an edge is, is read from count only once the
// path passes the store (see eventQuery.carryStored) or takes the edge, as
// around a loop, where they hold what the iteration before stored:
//
//	e := logger.Info().Ctx(ctx)
//	for range n {
//	    if cond {
//	        e = logger.Warn()
//	    }
//	    e = (&box{e}).v     // a new box, which holds nil before the store
//	}
//	e.Msg("x")              // reported
//
// For any other value, such as one with more steps, or one back through a
// Phi the path takes no edge of, they are all the places read on the way
// back to its events, which all holds.
func (ix *eventIndex) readNowOf(v ssa.Value, start eventStep, all map[ssaflow.PlaceKey]bool) eventReadNow {
	taken, _ := ix.phiOf(v)
	// pastPhi reports that step is of a Phi the path takes no edge of
	pastPhi := false
	for step := start; ; {
		ix.work++
		switch {
		case pastPhi, len(step.more) != 0, step.read == nil && len(step.next) > 1:
			return eventReadNow{reads: all}
		case step.read != nil:
			only := !step.readVariable && eventOnlyFieldsOf(step.read.Root())
			return eventReadNow{reads: map[ssaflow.PlaceKey]bool{*step.read: true}, onlyRead: only}
		case len(step.next) == 0 || step.next[0] == taken:
			return eventReadNow{}
		}
		_, pastPhi = step.next[0].(*ssa.Phi)
		step = ix.stepOf(step.next[0])
	}
}

// calleeStep is the step back from the receiver of c, which call runs: the
// receiver itself, or, for a method expression of a promoted method, what is
// at the embedded fields of the struct it is passed.
func (ix *eventIndex) calleeStep(c callee, call ssa.Instruction) eventStep {
	if c.Embedded == nil {
		return eventStep{next: []ssa.Value{c.Recv}}
	}
	call = c.ReadAt(call)
	addr, typ, read, ok := c.EmbeddedStart(call)
	if !ok {
		return eventStep{sources: []eventSource{{v: c.Recv}}}
	}
	at, _ := ssaflow.PlaceOf(addr)
	return ix.resolvedStep(ix.resolver().ResolveEmbedded(at, typ, c.Embedded, read, call), at.WithFields(c.Embedded))
}

// stepOf returns the step back from v, which it finds once:
//
//   - A method of the event that returns the event it runs on goes back to
//     its receiver (see eventOrigin).
//   - A Phi goes back to each edge but nil.
//   - A read from memory goes back to what resolve finds there.
//
// Any other value is an event of its own.
func (ix *eventIndex) stepOf(v ssa.Value) eventStep {
	if step, ok := ix.steps[v]; ok {
		return step
	}
	step := ix.findStep(v)
	ix.steps[v] = step
	return step
}

// findStep does the work of stepOf for a value not asked about yet.
func (ix *eventIndex) findStep(v ssa.Value) eventStep {
	switch val := v.(type) {
	case *ssa.Const:
		if ssaflow.IsNilConst(val) {
			return eventStep{nilable: true} // A nil event logs nothing
		}
	case *ssa.Call:
		if c, ok := calleeOf(&val.Call, ix.closures); ok && c.Recv != nil && c.returnsSameEvent() {
			return ix.calleeStep(c, val)
		}
	case *ssa.Phi:
		var step eventStep
		for _, edge := range ssaflow.LiveEdges(val) {
			if ssaflow.IsNilConst(edge) {
				step.nilable = true
			} else {
				step.next = append(step.next, edge)
			}
		}
		return step
	case *ssa.UnOp:
		if _, isLoad := ssaflow.AsLoad(val); isLoad {
			at, _ := ssaflow.PlaceOf(val.X)
			if sources, ok := ix.resolver().Resolve(val.X, val); ok {
				return ix.resolvedStep(sources, at)
			}
			if key, ok := ix.places.KeyOf(at); ok {
				// The event the function cannot tell that is at the place,
				// as for a pointer parameter
				return eventStep{sources: []eventSource{{at: key}}, read: &key}
			}
		}
	case *ssa.Field, *ssa.Index:
		if step, ok := ix.selectedStep(v); ok {
			return step
		}
	}
	return eventStep{sources: []eventSource{{v: v}}}
}

// selectedStep is the step back from v, a field of a struct value or an
// element of an array value, to what each read of it from memory can see
// (see ssaflow.LoadedSelection). A value selected from a Phi of such values
// is a read for each load an edge leads to. Each read is a step of the more
// of the step, which has nothing of its own, and none for an edge that is
// the zero value. ok is false when a read cannot be resolved.
func (ix *eventIndex) selectedStep(v ssa.Value) (eventStep, bool) {
	reads, ok := ssaflow.LoadedSelection(v)
	if !ok {
		return eventStep{}, false
	}
	var steps []eventStep
	for _, rd := range reads {
		sources, ok := ix.resolver().ResolveAt(rd.At, rd.Load)
		if !ok {
			return eventStep{}, false
		}
		step := ix.resolvedStep(sources, rd.At)
		step.load, step.through = rd.Load, rd.Through
		steps = append(steps, step)
	}
	return eventStep{more: steps}, true
}

// resolvedStep is the step back to sources, what a read of the place at can
// see. A source that resolve cannot tell is the event at that place, keyed as
// ssaflow.MatchedPlaces.KeyOf has it, so that two reads of it through the same
// pointer, loaded again for each, see the same event:
//
//	func() {
//	    h.e.Ctx(ctx)        // t0 = *h ; *&t0.e
//	    h.e.Msg("x")        // t5 = *h ; *&t5.e: the same event
//	}()
func (ix *eventIndex) resolvedStep(sources iter.Seq[ssaflow.Resolved], at ssaflow.Place) eventStep {
	read := at.Key()
	unknown, _ := ix.places.KeyOf(at) // At a global, its own key
	step := eventStep{read: &read, readVariable: at.Variable()}
	for src := range sources {
		switch {
		case src.V == nil:
			step.sources = append(step.sources, eventSource{at: unknown})
		case src.Pointer:
			step.sources = append(step.sources, eventSource{at: ssaflow.PlaceAt(src.V).Key()})
		case ssaflow.IsNilConst(src.V):
			step.nilable = true
		default:
			step.next = append(step.next, src.V)
		}
	}
	return step
}

// resolver returns a resolver that resolves a parameter of a func literal
// once at a time: one reached again, through a recursive call, adds nothing.
func (ix *eventIndex) resolver() ssaflow.Resolver {
	return ssaflow.Resolver{
		Positions: ix.positions,
		Closures:  ix.closures,
		Model:     zerologapi.Model{},
		Enter: func(param *ssa.Parameter, expand func()) {
			if ix.active[param] {
				return
			}
			ix.active[param] = true
			expand()
			delete(ix.active, param)
		},
	}
}

// eventRuns are the runs of an origin in a loop that a value can hold, each
// event it makes. The latest run is the one that ran last. An earlier run
// ran before it, as for a value kept from the last iteration. An element
// stored at an index computed in a loop, and read at another index, can hold
// any run.
type eventRuns struct {
	latest, earlier bool
	// anyAt are the places of the reads that can hold any run.
	anyAt map[ssaflow.PlaceKey]bool
	// anyLatest reports that one of anyAt can hold the latest run: a path
	// from the store to the read does not run the origin again.
	anyLatest bool
	// anyVariable reports that one of anyAt is an element at an index that is
	// not a constant.
	anyVariable bool
}

// add adds what a path that ends in run holds.
func (r *eventRuns) add(run eventRunState) {
	switch run.run {
	case eventRunLatest:
		r.latest = true
	case eventRunEarlier:
		r.earlier = true
	case eventRunAny:
		r.anyAt[run.at] = true
		r.anyVariable = r.anyVariable || run.variable
		r.anyLatest = r.anyLatest || run.latest
	}
}

// onlyEarlier reports whether a value with r never holds the latest run. A
// nil r is for an origin not in a loop, which has only one run. Any run read
// in the same iteration as it was stored can be the latest (#451):
//
//	for range 2 {
//	    s[k] = logger.Info().Ctx(ctx)
//	    s[m] = logger.Info()
//	    s[k].Msg("x")       // reported: m can be k
//	}
func (r *eventRuns) onlyEarlier() bool {
	return r != nil && !r.latest && !r.anyLatest
}

// alwaysSameRun reports whether a value with r and a value with o hold the
// event of the same run on every path: the origin is not in a loop, or both
// hold only the latest run.
func (r *eventRuns) alwaysSameRun(o *eventRuns) bool {
	onlyLatest := func(r *eventRuns) bool { return r.latest && !r.earlier && len(r.anyAt) == 0 }
	if r == nil || o == nil {
		return r == nil && o == nil
	}
	return onlyLatest(r) && onlyLatest(o)
}

// sameRun reports whether a value with r and a value with o can hold the
// event of the same run. Any run can be the same as any other, but at two
// elements at constant indices, which are two events:
//
//	for i := range 2 {
//	    evs[i] = logger.Info()
//	}
//	evs[0].Ctx(ctx)
//	evs[1].Msg("x")         // another run
func (r *eventRuns) sameRun(o *eventRuns) bool {
	if r == nil || o == nil {
		return true
	}
	known := func(r *eventRuns) bool { return r.latest || r.earlier }
	switch {
	case r.latest && o.latest, r.earlier && o.earlier:
		return true
	case len(r.anyAt) > 0 && known(o), len(o.anyAt) > 0 && known(r):
		return true
	case len(r.anyAt) == 0 || len(o.anyAt) == 0:
		return false
	case r.anyVariable || o.anyVariable:
		return true
	}
	for at := range r.anyAt {
		if o.anyAt[at] {
			return true
		}
	}
	return false
}

// eventRun is which run of an origin in a loop a value holds, on one path back
// to the origin.
type eventRun int

const (
	// eventRunLatest is the event of the latest run.
	eventRunLatest eventRun = iota
	// eventRunEarlier is the event of an earlier run.
	eventRunEarlier
	// eventRunAny is the event of any run.
	eventRunAny
)

// eventRunState is the run a path back to an origin holds so far, and, for
// any run, the read where it became any.
type eventRunState struct {
	run eventRun
	// at is the place read, for any run.
	at ssaflow.PlaceKey
	// variable reports that at is an element at an index that is not a
	// constant.
	variable bool
	// latest reports, for any run, that it can be the latest run.
	latest bool
}

// canBeLatest reports whether a path with s can hold the latest run.
func (s eventRunState) canBeLatest() bool {
	return s.run == eventRunLatest || s.run == eventRunAny && s.latest
}

// notLatest returns s without the latest run, for a path that runs the origin
// again before the use.
func (s eventRunState) notLatest() eventRunState {
	if s.run == eventRunLatest {
		s.run = eventRunEarlier
	}
	s.latest = false
	return s
}

// eventCtxRun is a Ctx call, and an origin it can run on.
type eventCtxRun struct {
	cc  *eventCtxCall
	src eventSource
}

// eventReach is a point, and an origin a path from it must not run.
type eventReach struct {
	from  ssaflow.WalkPoint
	avoid ssa.Instruction
}

// ctxRunsOf returns the runs of src that cc can run on, as eventQuery.runsOf
// does for the receiver.
func (ix *eventIndex) ctxRunsOf(cc *eventCtxCall, src eventSource) *eventRuns {
	key := eventCtxRun{cc, src}
	runs, ok := ix.ctxRuns[key]
	if !ok {
		if origin := ix.loopOrigin(src, cc.call.Parent()); origin != nil {
			if cc.runs == nil {
				cc.runs = ix.runGraphOf(cc.recv, cc.call)
			}
			runs = cc.runs.runsOf(src, origin)
		}
		ix.ctxRuns[key] = runs
	}
	return runs
}

// loopOrigin returns the instruction that makes src when it is in fn, and can
// run again after it runs, in a loop, or nil.
func (ix *eventIndex) loopOrigin(src eventSource, fn *ssa.Function) ssa.Instruction {
	origin, ok := src.v.(ssa.Instruction)
	if !ok || origin.Parent() != fn {
		return nil
	}
	loop, ok := ix.loops[origin]
	if !ok {
		after := ssaflow.WalkPointAfter(origin, ix.positions)
		loop = ix.reaches(after, origin)(ssaflow.WalkPointBefore(origin, ix.positions))
		ix.loops[origin] = loop
	}
	if !loop {
		return nil
	}
	return origin
}

// reaches returns a test of whether a path from the point from reaches a
// point without running origin, as ssaflow.WalkReachable does.
func (ix *eventIndex) reaches(from ssaflow.WalkPoint, origin ssa.Instruction) func(ssaflow.WalkPoint) bool {
	key := eventReach{from, origin}
	reaches, ok := ix.reachable[key]
	if !ok {
		reaches = ssaflow.WalkReachable(from, origin, ix.positions, &ix.work)
		ix.reachable[key] = reaches
	}
	return reaches
}

// eventRunGraph holds the values a receiver is the same event as, back to the
// events it can be, as eventIndex.expand finds them, with the point where
// each value is used. runsOf follows it from an event to the receiver, to
// find the runs of the event the receiver can hold.
type eventRunGraph struct {
	ix *eventIndex
	fn *ssa.Function
	// root stands for the receiver.
	root *eventRunVertex
	// vertices holds each value at each point it is used.
	vertices map[eventRunNode]*eventRunVertex
	// made holds the vertices that are each event, or the root.
	made map[eventSource][]*eventRunVertex
}

// eventRunNode is a value, and the point where it is used. The point is none
// out of the function of the receiver.
type eventRunNode struct {
	v   ssa.Value
	use ssaflow.WalkPoint
}

// eventRunVertex is a value at a point it is used, and its users: the values
// it is the same event as one step closer to the receiver.
type eventRunVertex struct {
	eventRunNode
	users []eventRunUse
}

// eventRunUse is a user of a value. stored is set when the user reads the
// value from memory.
type eventRunUse struct {
	by     *eventRunVertex
	stored *eventRunStore
}

// eventRunStore is a store that a read sees.
type eventRunStore struct {
	// after is the point after the store, and read the point of the read.
	after, read ssaflow.WalkPoint
	// at is the place read, and variable reports that it is an element at an
	// index that is not a constant.
	at       ssaflow.PlaceKey
	variable bool
	// other reports that the store is at an element whose index is not a
	// constant, and the read is at another place.
	other bool
}

// runGraphOf builds the graph of start, the step back from a receiver of the
// call at.
func (ix *eventIndex) runGraphOf(start eventStep, at ssa.Instruction) *eventRunGraph {
	g := &eventRunGraph{
		ix:       ix,
		fn:       at.Parent(),
		root:     &eventRunVertex{},
		vertices: make(map[eventRunNode]*eventRunVertex),
		made:     make(map[eventSource][]*eventRunVertex),
	}
	g.step(g.root, start, at)
	return g
}

// runsOf returns the runs of src, which origin makes in a loop, that the
// receiver can hold. A value holds an earlier run when,
// on its way from the origin, it is kept somewhere, such as at a Phi or in
// memory, and every path from there to where it is used runs the origin
// again:
//
//	var last *zerolog.Event // last = Phi(nil, e) at the top of the loop
//	for range n {
//	    e := logger.Info()
//	    if last != nil {
//	        last.Ctx(ctx)   // an earlier run
//	        e.Msg("x")      // the latest run
//	    }
//	    last = e
//	}
func (g *eventRunGraph) runsOf(src eventSource, origin ssa.Instruction) *eventRuns {
	runs := &eventRuns{anyAt: make(map[ssaflow.PlaceKey]bool)}
	type visit struct {
		x     *eventRunVertex
		state eventRunState
	}
	seen := make(map[visit]bool)
	var up func(x *eventRunVertex, state eventRunState)
	up = func(x *eventRunVertex, state eventRunState) {
		if x == g.root {
			runs.add(state)
			return
		}
		if def := g.pointAfter(x.v); state.canBeLatest() && def != nil && !g.reachesFrom(*def, x.use, origin) {
			state = state.notLatest() // The origin runs again before the use
		}
		if seen[visit{x, state}] {
			return
		}
		seen[visit{x, state}] = true
		g.ix.work++
		for _, u := range x.users {
			next := state
			switch st := u.stored; {
			case st == nil:
			case st.other:
				// The closest read to the receiver tells which element it is
				latest := state.canBeLatest() && g.reachesFrom(st.after, st.read, origin)
				next = eventRunState{run: eventRunAny, at: st.at, variable: st.variable, latest: latest}
			case next.canBeLatest() && !g.reachesFrom(st.after, st.read, origin):
				next = next.notLatest()
			}
			up(u.by, next)
		}
	}
	for _, x := range g.made[src] {
		up(x, eventRunState{})
	}
	return runs
}

// reachesFrom reports whether a path from the point from reaches to without
// running origin. A point that is none, out of the function, is reached.
func (g *eventRunGraph) reachesFrom(from, to ssaflow.WalkPoint, origin ssa.Instruction) bool {
	if from == (ssaflow.WalkPoint{}) || to == (ssaflow.WalkPoint{}) {
		return true
	}
	return g.ix.reaches(from, origin)(to)
}

// step adds what step, the step back from the value of x used by at, leads
// to.
func (g *eventRunGraph) step(x *eventRunVertex, step eventStep, at ssa.Instruction) {
	for _, src := range step.sources {
		g.made[src] = append(g.made[src], x)
	}
	use := g.pointBefore(at)
	for _, next := range step.next {
		if step.read == nil {
			g.value(next, use, eventRunUse{by: x})
		} else {
			g.stored(next, use, *step.read, step.readVariable, x)
		}
	}
	for _, m := range step.more {
		g.selected(x, m, at)
	}
}

// selected adds what m, a read of step.more for the value of x used by at,
// leads to. The value is taken from the load through each Phi of m.through,
// used at the end of the predecessor of the edge, as value does for a Phi of
// events, so that a Phi at the top of a loop tells an earlier run. The load
// reads what the stores before it left:
//
//	t2 = phi [0: W{}, 6: t12] #last   // at the top of the loop
//	t14 = t2.Event                    // x: read from the load of t12, past t2
func (g *eventRunGraph) selected(x *eventRunVertex, m eventStep, at ssa.Instruction) {
	use := g.pointBefore(at)
	hop := func(v ssa.Value) {
		node := eventRunNode{v, use}
		next, ok := g.vertices[node]
		if !ok {
			next = &eventRunVertex{eventRunNode: node}
			g.vertices[node] = next
			g.ix.work++
		}
		next.users = append(next.users, eventRunUse{by: x})
		x = next
	}
	for _, e := range m.through {
		hop(e.Phi)
		use = ssaflow.WalkPoint{}
		pred := e.Phi.Block().Preds[e.Index]
		if p := g.pointAfter(pred.Instrs[len(pred.Instrs)-1]); p != nil {
			use = *p
		}
	}
	hop(m.load.(ssa.Value))
	g.step(x, m, m.load)
}

// value adds v, used at the point use by u.
func (g *eventRunGraph) value(v ssa.Value, use ssaflow.WalkPoint, u eventRunUse) {
	node := eventRunNode{v, use}
	if x, ok := g.vertices[node]; ok {
		x.users = append(x.users, u)
		return
	}
	x := &eventRunVertex{eventRunNode: node, users: []eventRunUse{u}}
	g.vertices[node] = x
	g.ix.work++
	phi, ok := v.(*ssa.Phi)
	if !ok {
		instr, _ := v.(ssa.Instruction)
		g.step(x, g.ix.stepOf(v), instr)
		return
	}
	for i, edge := range ssaflow.LiveEdges(phi) {
		if ssaflow.IsNilConst(edge) {
			continue
		}
		pred := phi.Block().Preds[i]
		end := ssaflow.WalkPoint{}
		if p := g.pointAfter(pred.Instrs[len(pred.Instrs)-1]); p != nil {
			end = *p
		}
		g.value(edge, end, eventRunUse{by: x})
	}
}

// stored adds v, a value stored that a read of the place at sees at the point
// read, as used by x. The value is used where it is stored.
func (g *eventRunGraph) stored(v ssa.Value, read ssaflow.WalkPoint, at ssaflow.PlaceKey, variable bool, x *eventRunVertex) {
	var stores []*ssa.Store
	for _, ref := range *v.Referrers() {
		store, ok := ref.(*ssa.Store)
		if !ok || store.Val != v || store.Parent() != g.fn {
			continue
		}
		if place, _ := ssaflow.PlaceOf(store.Addr); place.Key() == at || place.Variable() {
			stores = append(stores, store)
		}
	}
	if len(stores) == 0 {
		g.value(v, read, eventRunUse{by: x}) // Stored where it cannot be told
		return
	}
	for _, store := range stores {
		place, _ := ssaflow.PlaceOf(store.Addr)
		st := &eventRunStore{after: *g.pointAfter(store), read: read, at: at, variable: variable, other: place.Key() != at}
		g.value(v, g.pointBefore(store), eventRunUse{by: x, stored: st})
	}
}

// pointBefore returns the point before instr, or none when instr is nil or
// not in the function.
func (g *eventRunGraph) pointBefore(instr ssa.Instruction) ssaflow.WalkPoint {
	if instr == nil || instr.Parent() != g.fn {
		return ssaflow.WalkPoint{}
	}
	return ssaflow.WalkPointBefore(instr, g.ix.positions)
}

// pointAfter returns the point after v, an instruction of the function, or nil
// for any other value.
func (g *eventRunGraph) pointAfter(v any) *ssaflow.WalkPoint {
	instr, ok := v.(ssa.Instruction)
	if !ok || instr.Parent() != g.fn {
		return nil
	}
	p := ssaflow.WalkPointAfter(instr, g.ix.positions)
	return &p
}
