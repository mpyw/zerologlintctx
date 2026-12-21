// The transfer of zerolog calls, by what zerologapi.Classify
// says of them, and the verdict at a terminator.
//
//declscope:namespace transfer
package abstract

import (
	"go/types"

	"golang.org/x/tools/go/ssa"

	"github.com/mpyw/zerologlintctx/internal/abstract/domain"
	"github.com/mpyw/zerologlintctx/internal/zerologapi"
)

// transferZerolog transfers a zerolog call by what Classify says
// of it. instr is the call, go or defer statement it runs in, or
// nil for a deferred call applied at a return, whose verdict is
// recorded against the defer statement by the caller through
// plan's position in ctx.deferredInstr.
func (ctx *fixpointContext) transferZerolog(st *domain.State, instr ssa.Instruction, cc *ssa.CallCommon, plan transferCallPlan, mode transferCallMode) domain.Value {
	api := plan.api
	if plan.hasRecv && (api.Recv == zerologapi.TypeLogger || api.Recv == zerologapi.TypeContext) {
		// A bound method on a Logger or Context variable
		// binds its address; the receiver is what the
		// address holds at the call.
		recv := domain.Value{}
		for _, t := range plan.recv.Points.Tokens {
			if t >= 0 {
				if ptr, isPtr := types.Unalias(ctx.e.Objects[t].Typ).Underlying().(*types.Pointer); isPtr &&
					zerologapi.TypeOf(ptr.Elem()) == api.Recv {
					recv.JoinInto(ctx.transferLoad(st, domain.ObjectValue(int(t)), plan.recvVal, ptr.Elem()))
					continue
				}
			}
			recv.AddToken(t)
		}
		if len(plan.recv.Points.Tokens) > 0 {
			plan.recv = recv
		}
	}
	// A func literal or interface value given to zerolog may be
	// called by it, as a marshaler or a hook is: it escapes.
	for _, arg := range plan.args {
		if api.Kind != zerologapi.KindInPlaceUpdate {
			ctx.transferEscapeFuncs(st, arg)
		}
	}
	switch api.Kind {
	case zerologapi.KindTerminator:
		report := ctx.transferVerdictRecv(plan, st, mode != transferModeCall)
		if mode == transferModeGo && instr != nil {
			ctx.goChecks = append(ctx.goChecks, fixpointGoCheck{
				instr: instr, direct: false, plan: plan.clone(),
				st: ctx.transferFilteredState(st, []domain.Value{plan.recv, plan.recvAddr}),
			})
		} else if instr != nil {
			ctx.checkRecord(instr, false, report)
		} else {
			ctx.transferRecordDeferred(cc, false, report)
		}
		return domain.Value{}
	case zerologapi.KindDirectLog:
		report := true
		if plan.hasRecv {
			report = ctx.transferVerdictRecv(plan, st, mode != transferModeCall)
		}
		if mode == transferModeGo && instr != nil {
			ctx.goChecks = append(ctx.goChecks, fixpointGoCheck{
				instr: instr, direct: true, plan: plan.clone(),
				st: ctx.transferFilteredState(st, []domain.Value{plan.recv, plan.recvAddr}),
			})
		} else if instr != nil {
			ctx.checkRecord(instr, true, report)
		} else {
			ctx.transferRecordDeferred(cc, true, report)
		}
		if plan.result != nil {
			return ctx.transferUnknownResult(instr, plan.result)
		}
		return domain.Value{}
	case zerologapi.KindSource:
		return ctx.transferSource(st, instr, plan, mode)
	case zerologapi.KindNil:
		// Discard disables its receiver and returns nil, but a
		// Msg on the receiver still runs the event's hooks, so
		// disabled joins the provenance the receiver had rather
		// than replacing it.
		prov := domain.ProvDisabled
		for _, t := range plan.recv.Points.Tokens {
			switch {
			case t == domain.TokenNil:
				prov |= domain.ProvDisabled
			case t == domain.TokenUnknown:
				prov |= domain.ProvUnknown
			case t >= 0:
				prov |= ctx.e.ProvOf(st, int(t))
			}
		}
		for _, t := range plan.recv.Points.Tokens {
			if t >= 0 {
				ctx.transferWriteProv(st, int(t), domain.ProvDisabled, false)
			}
		}
		if mode != transferModeGo && ctx.transferMustProvGuardable(plan) {
			ctx.e.SetMustProv(st, ctx.fn, plan.recv, ctx.transferMustIdentity(plan.recvVal), prov)
		}
		return domain.TokenValue(domain.TokenNil)
	case zerologapi.KindInPlaceUpdate:
		ctx.transferUpdateContext(st, instr, plan)
		return domain.Value{}
	default:
		// A chain or handoff, and a zerolog function that makes a
		// value of a zerolog type, such as zerolog.New, Nop, Dict
		// and the global logger functions of zerolog/log.
		if api.Result == zerologapi.TypeNone {
			if plan.result != nil {
				return ctx.transferUnknownResult(instr, plan.result)
			}
			return domain.Value{}
		}
		if api.SameAsRecv {
			return plan.recv.Clone()
		}
		prov := domain.ProvNone
		if plan.hasRecv {
			prov = ctx.transferRecvProv(st, plan.recv, ctx.transferMustIdentity(plan.recvVal), api.Keeps)
		}
		return ctx.transferMakeZerologValue(st, instr, api.Result, plan.result, prov, plan.recv)
	}
}

// transferVerdictRecv is the verdict on a plan's receiver. A pointer
// receiver is read through at the call, so a deferred or goroutine
// call sees what the pointer holds then, not at registration.
//
//declscope:shared // the transfer, used by fixpoint
func (ctx *fixpointContext) transferVerdictRecv(plan transferCallPlan, st *domain.State, reload bool) bool {
	recv := plan.recv
	if reload && plan.recvType != nil && len(plan.recvAddr.Points.Tokens) > 0 {
		recv = ctx.transferLoad(st, plan.recvAddr, plan.recvAddrVal, plan.recvType)
		if plan.tf != nil {
			recv = ctx.transferResolveEmbeddedValue(st, recv, plan.tf, plan.api)
		}
		return ctx.e.checkVerdict(recv, st)
	}
	if plan.recvVal != nil {
		if ptr, isPtr := types.Unalias(plan.recvVal.Type()).Underlying().(*types.Pointer); isPtr {
			if zerologapi.TypeOf(ptr.Elem()) == zerologapi.TypeLogger {
				recv = ctx.transferLoad(st, recv, plan.recvVal, ptr.Elem())
			}
		}
	} else if plan.api.Recv == zerologapi.TypeLogger {
		// A bound method on a Logger pointer: the receiver is
		// read through at the call, as above.
		for _, t := range recv.Points.Tokens {
			if t < 0 {
				continue
			}
			if ptr, isPtr := types.Unalias(ctx.e.Objects[t].Typ).Underlying().(*types.Pointer); isPtr &&
				zerologapi.TypeOf(ptr.Elem()) == zerologapi.TypeLogger {
				recv = ctx.transferLoad(st, recv, plan.recvVal, ptr.Elem())
				break
			}
		}
	}
	if prov, ok := st.MustProvOf(recv, ctx.transferMustIdentity(plan.recvVal)); ok {
		// The in-place call on this same token set set the
		// provenance this verdict reads.
		return !prov.MustHaveContext() && prov != domain.ProvDisabled
	}
	return ctx.e.checkVerdict(recv, st)
}

// transferRecordDeferred records a deferred terminator's verdict against
// its defer statement.
func (ctx *fixpointContext) transferRecordDeferred(cc *ssa.CallCommon, direct, report bool) {
	if ctx.deferredInstr != nil {
		ctx.checkRecord(ctx.deferredInstr, direct, report)
	}
}

// transferRecvProv is the provenance a value made from recv carries: the
// join over its tokens of their provenances filtered by keeps. A
// nil token contributes disabled, an unknown token unknown.
func (ctx *fixpointContext) transferRecvProv(st *domain.State, recv domain.Value, identity string, keeps zerologapi.Sources) domain.Prov {
	e := ctx.e
	if fact, ok := st.MustProvOf(recv, identity); ok {
		return domain.KeepsProv(fact, keeps)
	}
	var prov domain.Prov
	for _, t := range recv.Points.Tokens {
		switch t {
		case domain.TokenNil:
			prov |= domain.ProvDisabled
		case domain.TokenUnknown:
			prov |= domain.KeepsProv(domain.ProvUnknown, keeps)
		default:
			prov |= domain.KeepsProv(e.ProvOf(st, int(t)), keeps)
		}
	}
	if prov == 0 {
		prov = domain.ProvNone
	}
	return prov
}

// transferMakeZerologValue makes the event, Logger or Context domain.Object of a
// call site, with provenance prov, and returns its value. Where an
// earlier instance of the site is kept live, prov joins the site
// domain.Object's provenance; otherwise it replaces it. A receiver that
// may be nil makes a value that may be nil.
func (ctx *fixpointContext) transferMakeZerologValue(st *domain.State, instr ssa.Instruction, result zerologapi.Type, resultType types.Type, prov domain.Prov, recv domain.Value) domain.Value {
	e := ctx.e
	kind := domain.ObjectEvent
	switch result {
	case zerologapi.TypeLogger:
		kind = domain.ObjectLogger
	case zerologapi.TypeContext:
		kind = domain.ObjectContext
	}
	if instr == nil {
		// A deferred call applied at a return makes its value
		// there; the site is the defer statement, which the
		// caller keeps in ctx.deferredInstr.
		instr = ctx.deferredInstr
	}
	if instr == nil {
		return e.UnknownValue(resultType)
	}
	obj := e.SiteObj(instr, kind, resultType, ctx.transferLoopSite(instr))
	if e.Objects[obj].Loop && ctx.transferOtherLiveReference(st, obj, nil) {
		st.Prov[obj] = e.OwnProvOf(st, obj) | prov
	} else {
		st.Prov[obj] = prov
	}
	ctx.writes.recordProv(obj)
	ctx.e.DropMustProv(st, []int{obj}, "")
	val := domain.ObjectValue(obj)
	if recv.HasToken(domain.TokenNil) && len(recv.Points.Tokens) > 1 {
		val.AddToken(domain.TokenNil)
	}
	// An unknown receiver may be nil, and a copy of a nil event is
	// nil: the result of an event-making call may be nil.
	if result == zerologapi.TypeEvent && recv.HasToken(domain.TokenUnknown) {
		val.AddToken(domain.TokenNil)
	}
	if len(recv.Points.Tokens) == 1 && recv.HasToken(domain.TokenNil) {
		return domain.TokenValue(domain.TokenNil)
	}
	return val
}

// transferSource transfers a Ctx call.
func (ctx *fixpointContext) transferSource(st *domain.State, instr ssa.Instruction, plan transferCallPlan, mode transferCallMode) domain.Value {
	api := plan.api
	fresh := domain.Freshness(0)
	if len(plan.args) > 0 {
		fresh = plan.args[0].Fresh
	}
	prov := domain.SourceProv(api.Source, fresh)
	switch api.Recv {
	case zerologapi.TypeEvent:
		// Event.Ctx writes the objects its receiver may hold, in
		// place, and returns its receiver.
		strong := mode != transferModeGo && ctx.transferStrongProv(st, plan)
		for _, t := range plan.recv.Points.Tokens {
			if t < 0 {
				continue
			}
			if strong {
				// Disabled is kept: a disabled event that gets a
				// context still logs nothing.
				ctx.transferWriteProv(st, int(t),
					prov|(ctx.e.OwnProvOf(st, int(t))&domain.ProvDisabled), true)
			} else {
				ctx.transferWriteProv(st, int(t), prov, false)
			}
		}
		if mode != transferModeGo && ctx.transferMustProvGuardable(plan) {
			ctx.e.SetMustProv(st, ctx.fn, plan.recv, ctx.transferMustIdentity(plan.recvVal), prov)
		}
		return plan.recv.Clone()
	case zerologapi.TypeContext:
		// Context.Ctx makes a Context whose Logger carries the
		// context, joined with what the receiver already had.
		kept := ctx.transferRecvProv(st, plan.recv, ctx.transferMustIdentity(plan.recvVal), api.Keeps)
		kept &^= domain.ProvNone | domain.ProvFresh | domain.ProvUnknown
		return ctx.transferMakeZerologValue(st, instr, api.Result, plan.result, kept|prov, plan.recv)
	default:
		// zerolog.Ctx or log.Ctx: the Logger stored in the
		// context, or a fresh one.
		return ctx.transferMakeZerologValue(st, instr, api.Result, plan.result, prov, domain.Value{})
	}
}

// transferMustProvGuardable reports whether an in-place call
// may record a provenance fact. A loop site written in a loop
// is another instance on a later iteration, and a deferred
// verdict at a return cannot tell which iteration wrote it.
// A receiver read through a global may be another object on
// the next read, as another goroutine may replace it.
func (ctx *fixpointContext) transferMustProvGuardable(plan transferCallPlan) bool {
	for _, t := range plan.recv.Points.Tokens {
		if t >= 0 && ctx.e.Objects[t].Loop {
			return false
		}
	}
	seen := make(map[ssa.Value]bool)
	var walk func(v ssa.Value) bool
	walk = func(v ssa.Value) bool {
		if v == nil || seen[v] {
			return true
		}
		seen[v] = true
		if _, isGlobal := v.(*ssa.Global); isGlobal {
			return false
		}
		switch v := v.(type) {
		case *ssa.UnOp:
			return walk(v.X)
		case *ssa.FieldAddr:
			return walk(v.X)
		case *ssa.Field:
			return walk(v.X)
		case *ssa.Extract:
			return walk(v.Tuple)
		case *ssa.Convert:
			return walk(v.X)
		case *ssa.ChangeType:
			return walk(v.X)
		case *ssa.TypeAssert:
			return walk(v.X)
		case *ssa.Call:
			for _, arg := range v.Call.Args {
				if !walk(arg) {
					return false
				}
			}
		case *ssa.Phi:
			for _, edge := range v.Edges {
				if !walk(edge) {
					return false
				}
			}
		}
		return true
	}
	return walk(plan.recvVal)
}

// transferStrongProv reports whether an in-place call may replace
// the provenance of its receiver's object: the receiver holds
// exactly that one object, and the object is exact as a cell of
// it would be (transferExactObject).
func (ctx *fixpointContext) transferStrongProv(st *domain.State, plan transferCallPlan) bool {
	if len(plan.recv.Points.Tokens) != 1 {
		return false
	}
	t := plan.recv.Points.Tokens[0]
	return t >= 0 && ctx.transferExactObject(st, int(t), plan.recvVal)
}

// transferUpdateContext transfers Logger.UpdateContext: the func
// it is given runs on a Context of the Logger, and what
// Context.Ctx sets in it is dropped, so the Logger keeps the
// provenance it had.
func (ctx *fixpointContext) transferUpdateContext(st *domain.State, instr ssa.Instruction, plan transferCallPlan) {
	e := ctx.e
	if len(plan.args) == 0 {
		return
	}
	prov := ctx.transferRecvProv(st, plan.recv, ctx.transferMustIdentity(plan.recvVal), zerologapi.AllSources)
	contextVal := ctx.transferMakeZerologValue(st, instr, zerologapi.TypeContext,
		types.Universe.Lookup("any").Type(), prov, plan.recv)
	// The callback is a func value: apply each literal it may hold
	// with the Context as its argument. A callback the analysis
	// cannot see changes the Logger in place from a Context it
	// does not name, so the Logger and its aliases join unknown.
	ran := false
	for _, t := range plan.args[0].Points.Tokens {
		if t >= 0 && e.Objects[t].Kind == domain.ObjectFunc {
			fn := e.Objects[t].Fn
			bindings := ctx.transferBindingsOf(st, int(t))
			if e.summaryJoinEntry(fn, st, []domain.Value{contextVal}, bindings) {
				e.dirty = true
			}
			ctx.applySummary(st, fn, nil)
			ran = true
		}
	}
	if !ran {
		ctx.transferEscapeFuncs(st, plan.args[0])
		for _, t := range plan.recv.Points.Tokens {
			if t >= 0 {
				ctx.transferWriteProv(st, int(t), domain.ProvUnknown, false)
			}
		}
	}
}
