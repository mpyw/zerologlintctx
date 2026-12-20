// The transfer of calls: resolving a call to its plans, applying
// summaries, interference and havoc, builtins and sync.Pool.
//
//declscope:namespace transfer
package abstract

import (
	"fmt"
	"go/token"
	"go/types"
	"strconv"
	"strings"

	"golang.org/x/tools/go/ssa"

	"github.com/mpyw/zerologlintctx/internal/abstract/domain"
	"github.com/mpyw/zerologlintctx/internal/zerologapi"
)

// transferMakeClosure transfers making a func literal value: its
// bindings are stored in its cells, and its creation state is kept
// for a literal that is never called.
func (ctx *fixpointContext) transferMakeClosure(st *domain.State, instr *ssa.MakeClosure) {
	e := ctx.e
	fn := instr.Fn.(*ssa.Function)
	e.recordCallEdge(ctx.fn, fn)
	obj := e.closureObj(instr, fn, ctx.transferLoopSite(instr))
	for i, binding := range instr.Bindings {
		if i < len(fn.FreeVars) {
			ctx.transferRecordBindingIdentity(fn.FreeVars[i], binding)
		}
		cell := domain.Cell{Obj: obj, Path: "bind" + strconv.Itoa(i)}
		e.CellTypes[cell] = binding.Type()
		val := ctx.transferValue(st, binding)
		ctx.transferStoreCell(st, cell, val, binding.Type(), true, false)
	}
	creation := ctx.transferCreationState(st, obj)
	if cur, ok := e.closureCreations[obj]; ok {
		cur.JoinInto(&e.Table, creation, true)
	} else {
		e.closureCreations[obj] = creation
	}
	ctx.transferSetResult(st, instr, domain.ObjectValue(obj))
}

// transferRecordBindingIdentity records that free captures the
// choice binding holds, so the identity of free is the identity of
// binding: the holder a literal writes through is the holder its
// maker reads after the call, and a must-write fact guarded by the
// one is guarded by the other. A free variable made with two
// identities keeps its own, and no fact crosses.
func (ctx *fixpointContext) transferRecordBindingIdentity(free *ssa.FreeVar, binding ssa.Value) {
	e := ctx.e
	if e.bindingAmbiguous[free] {
		return
	}
	identity := ctx.transferMustIdentity(binding)
	if identity == "" {
		e.bindingAmbiguous[free] = true
		delete(e.bindingIdentities, free)
		e.identityCache = make(map[ssa.Value]string)
		return
	}
	if cur, ok := e.bindingIdentities[free]; ok {
		if cur != identity {
			e.bindingAmbiguous[free] = true
			delete(e.bindingIdentities, free)
			e.identityCache = make(map[ssa.Value]string)
		}
		return
	}
	e.bindingIdentities[free] = identity
	// Identities derived from free may already be memoized under
	// its own name.
	e.identityCache = make(map[ssa.Value]string)
}

// transferEscapeFuncs seeds every func literal in val with an unknown
// entry, in the state st, and joins its writes into st as
// interference: it may run at any later point.
func (ctx *fixpointContext) transferEscapeFuncs(st *domain.State, val domain.Value) {
	e := ctx.e
	for _, t := range val.Points.Tokens {
		if t < 0 || e.Objects[t].Kind != domain.ObjectFunc {
			continue
		}
		fn := e.Objects[t].Fn
		if fn == nil {
			continue
		}
		e.markEscaped(int(t))
		e.recordCallEdge(ctx.fn, fn)
		bindings := ctx.transferBindingsOf(st, int(t))
		// The objects it captured may be written concurrently.
		for obj := range e.transferReachableObjects(st, bindings, false, false, nil, 0) {
			st.Concurrent[obj] = true
		}
		args := make([]domain.Value, len(fn.Params))
		for i, param := range fn.Params {
			args[i] = e.UnknownOriginValue(param.Type(), fmt.Sprintf("param:%p", param), true, fn)
		}
		if e.summaryJoinEntry(fn, st, args, bindings) {
			e.dirty = true
		}
		ctx.transferApplyInterference(st, fn)
	}
	for _, f := range val.Fields {
		ctx.transferEscapeFuncs(st, *f)
	}
}

// transferBindingsOf is the closure bindings held in the cells of a func
// domain.Object.
func (ctx *fixpointContext) transferBindingsOf(st *domain.State, obj int) []domain.Value {
	fn := ctx.e.Objects[obj].Fn
	if fn == nil {
		return nil
	}
	bindings := make([]domain.Value, len(fn.FreeVars))
	for i, free := range fn.FreeVars {
		cell := domain.Cell{Obj: obj, Path: "bind" + strconv.Itoa(i)}
		bindings[i] = ctx.transferLoadCell(st, cell, free.Type())
	}
	return bindings
}

// transferApplyInterference joins the writes of fn's functionSummary into st, as a
// call that may run at any point does: even a must-write only
// joins, since st may be read before it runs.
func (ctx *fixpointContext) transferApplyInterference(st *domain.State, fn *ssa.Function) {
	if ctx.appliedSummaries != nil {
		ctx.appliedSummaries[fn] = true
	}
	e := ctx.e
	sum := e.summaries[fn]
	if sum == nil || sum.exit == nil || sum.exit.Bottom {
		return
	}
	for cell := range sum.mayCells {
		if val, ok := sum.exit.Cells[cell]; ok {
			e.summaryJoinCell(st, cell, val)
			ctx.writes.cells[cell] = true
			if e.writtenCells[ctx.fn] == nil {
				e.writtenCells[ctx.fn] = make(map[domain.Cell]bool)
			}
			e.writtenCells[ctx.fn][cell] = true
		}
	}
	for obj := range sum.mayProv {
		st.Prov[obj] = e.OwnProvOf(st, obj) | e.OwnProvOf(sum.exit, obj)
		ctx.writes.prov[obj] = true
	}
	// The weak writes of the summary join by writer, as a write
	// of the caller would: an alias of what it wrote reads them.
	for key, writers := range sum.exit.WeakCells {
		held := st.WeakCells[key] == writers
		for writer, val := range writers.Writers {
			if !held {
				st.WeakCellWrite(key, writer, val)
			}
			ctx.writes.recordWeakCell(key, writer)
		}
	}
	for typeKey, writers := range sum.exit.WeakProv {
		held := st.WeakProv[typeKey] == writers
		for writer, prov := range writers.Writers {
			if !held {
				st.WeakProvWrite(typeKey, writer, prov)
			}
			ctx.writes.recordWeakProv(typeKey, writer)
		}
	}
	for obj := range sum.exit.Concurrent {
		st.Concurrent[obj] = true
	}
	// What it may write may be written again at any later point,
	// so it may not guard a must-write fact from here on: a
	// goroutine that stores to a global is the shape, and the
	// global is not reached from the call's arguments.
	for cell := range sum.mayCells {
		st.Concurrent[cell.Obj] = true
	}
	for obj := range sum.mayProv {
		st.Concurrent[obj] = true
	}
	var cells []domain.Cell
	for cell := range sum.mayCells {
		cells = append(cells, cell)
	}
	e.DropMustCells(st, cells, "")
	var objs []int
	for obj := range sum.mayProv {
		objs = append(objs, obj)
	}
	e.DropMustProv(st, objs, "")
}

// transferCallKind is what a resolved call does.
type transferCallKind int

const (
	transferCallKnown   transferCallKind = iota // a function of the package, by functionSummary
	transferCallZerolog                         // a zerolog function or method, by Classify
	transferCallUnseen                          // a call the analysis cannot see: havoc
	transferCallBuiltin
	transferCallPool // sync.Pool Get or Put
	transferCallFreshContext
	transferCallDerivedContext // context.WithValue and its kin
)

// transferCallMode is how a call runs: now, in a goroutine, or deferred.
type transferCallMode int

const (
	transferModeCall transferCallMode = iota
	transferModeGo
	transferModeDefer
)

// transferCallPlan is a resolved call.
//
//declscope:shared // the transfer, used by summary, fixpoint and check
type transferCallPlan struct {
	//
	//declscope:private
	kind transferCallKind
	//
	//declscope:private
	fn *ssa.Function // transferCallKnown
	//
	//declscope:private
	bindings []domain.Value
	//
	//declscope:private
	api zerologapi.Method // transferCallZerolog
	//
	//declscope:private
	tf *types.Func
	//
	//declscope:private
	recv domain.Value
	//
	//declscope:private
	recvVal ssa.Value
	//
	//declscope:private
	recvAddr domain.Value
	//
	//declscope:private
	recvAddrVal ssa.Value
	//
	//declscope:private
	recvType types.Type
	//
	//declscope:private
	hasRecv bool
	//
	//declscope:private
	args []domain.Value
	//
	//declscope:private
	builtin string
	//
	//declscope:private
	result types.Type
}

//declscope:shared // the transfer, used by summary, fixpoint and check
func (p transferCallPlan) clone() transferCallPlan {
	out := p
	out.bindings = summaryCloneValues(p.bindings)
	out.args = summaryCloneValues(p.args)
	out.recv = p.recv.Clone()
	out.recvAddr = p.recvAddr.Clone()
	return out
}

// joinInto joins o's snapshot values into p, for two registrations
// of one defer statement.
//
//declscope:shared // the transfer, used by summary, fixpoint and check
func (p *transferCallPlan) joinInto(o transferCallPlan) bool {
	changed := false
	joinValues := func(dst, src []domain.Value) {
		for i := range dst {
			if i < len(src) {
				joined := dst[i].Clone()
				joined.JoinInto(src[i])
				if !joined.Equal(dst[i]) {
					dst[i] = joined
					changed = true
				}
			}
		}
	}
	joinValues(p.args, o.args)
	joinValues(p.bindings, o.bindings)
	if o.hasRecv {
		if !p.hasRecv {
			p.recv, p.hasRecv = o.recv.Clone(), true
			p.recvAddr, p.recvAddrVal, p.recvType = o.recvAddr.Clone(), o.recvAddrVal, o.recvType
			changed = true
		} else {
			joined := p.recv.Clone()
			joined.JoinInto(o.recv)
			if !joined.Equal(p.recv) {
				p.recv = joined
				changed = true
			}
			joined = p.recvAddr.Clone()
			joined.JoinInto(o.recvAddr)
			if !joined.Equal(p.recvAddr) {
				p.recvAddr = joined
				changed = true
			}
		}
	}
	return changed
}

// transferRecvAddrOf is the address recvVal was loaded from, when
// it was: a deferred or goroutine call is judged on what the
// address holds then, not on the value loaded at registration.
func (ctx *fixpointContext) transferRecvAddrOf(st *domain.State, plan *transferCallPlan) {
	load, isLoad := plan.recvVal.(*ssa.UnOp)
	if !isLoad || load.Op != token.MUL {
		return
	}
	plan.recvAddr = ctx.transferValueOf(st, load.X)
	plan.recvAddrVal = load.X
	plan.recvType = load.Type()
}

// transferDeclaredSynthetic reports whether fn is a declared
// function or method, as opposed to a synthetic wrapper: the SSA
// builder marks a declared function it made from type information
// "from type information", and one it made on demand for a method
// of an imported type "from type information (on demand)". The
// second was taken for a wrapper, whose body is never built, so a
// terminator on an event from zerolog/log was an unseen call and
// never judged (topaz requestID).
func transferDeclaredSynthetic(fn *ssa.Function) bool {
	return fn.Synthetic == "" ||
		strings.HasPrefix(fn.Synthetic, "from type information")
}

// transferResolveCall resolves a call to one or more plans: a call through
// a value that may hold several func literals is one plan each.
func (ctx *fixpointContext) transferResolveCall(st *domain.State, cc *ssa.CallCommon) []transferCallPlan {
	e := ctx.e
	args := make([]domain.Value, len(cc.Args))
	for i, arg := range cc.Args {
		args[i] = ctx.transferValue(st, arg)
	}
	result := transferCallResultType(cc)
	if cc.IsInvoke() {
		recv := ctx.transferValue(st, cc.Value)
		// An invoke on a value that may hold an event is checked
		// as the terminator it names; on a Logger, as direct
		// logging. Anything else is unseen.
		for _, t := range recv.Points.Tokens {
			if t < 0 {
				continue
			}
			obj := e.Objects[t]
			if (obj.Kind == domain.ObjectEvent || zerologapi.TypeOf(obj.Typ) == zerologapi.TypeEvent) &&
				cc.Method.Signature().Results().Len() == 0 {
				return []transferCallPlan{{
					kind: transferCallZerolog, tf: cc.Method, recv: recv, recvVal: cc.Value,
					hasRecv: true, args: args, result: result,
					api: zerologapi.Method{Kind: zerologapi.KindTerminator, Recv: zerologapi.TypeEvent},
				}}
			}
			if (obj.Kind == domain.ObjectLogger || zerologapi.TypeOf(obj.Typ) == zerologapi.TypeLogger) &&
				cc.Method.Signature().Results().Len() == 0 {
				return []transferCallPlan{{
					kind: transferCallZerolog, tf: cc.Method, recv: recv, recvVal: cc.Value,
					hasRecv: true, args: args, result: result,
					api: zerologapi.Method{Kind: zerologapi.KindDirectLog, Recv: zerologapi.TypeLogger},
				}}
			}
		}
		return []transferCallPlan{{kind: transferCallUnseen, recv: recv, hasRecv: true, args: args, result: result}}
	}
	if builtin, isBuiltin := cc.Value.(*ssa.Builtin); isBuiltin {
		return []transferCallPlan{{kind: transferCallBuiltin, builtin: builtin.Name(), args: args, result: result}}
	}
	if fn := cc.StaticCallee(); fn != nil {
		// A synthetic wrapper's Object is the method it wraps,
		// but its receiver is a binding or an argument of the
		// wrapper, not the first argument of the call: it is
		// resolved by the wrapper plan below, not as a
		// declared zerolog call.
		if tf, isFunc := fn.Object().(*types.Func); isFunc && transferDeclaredSynthetic(fn) {
			if plan, ok := ctx.transferDeclaredPlan(st, cc, fn, tf, args, result); ok {
				return []transferCallPlan{plan}
			}
		}
		// A func literal called where it is made, or a wrapper
		// (a bound method, a method expression, a promoted
		// method) called directly.
		var bindings []domain.Value
		if mc, isClosure := cc.Value.(*ssa.MakeClosure); isClosure {
			// The bindings are what the closure object holds:
			// the values at its creation, which may no longer be
			// live at the call.
			bindings = ctx.transferBindingsOf(st, e.closureObj(mc, fn, false))
		}
		if plan, ok := ctx.transferWrapperPlan(st, cc, fn, bindings, args, result); ok {
			return []transferCallPlan{plan}
		}
		if !ctx.transferKnownCallee(fn) {
			// A wrapper of a function of another package is
			// an unseen call, as the function itself is: its
			// summary is never built, and applying it gave a
			// bottom result, which joined with a nil return
			// made the caller's error branch unreachable
			// (topaz parseAuthHeader, through AsertoError.Msg).
			return []transferCallPlan{{kind: transferCallUnseen, args: args, result: result}}
		}
		e.ensureFunc(fn)
		return []transferCallPlan{{kind: transferCallKnown, fn: fn, bindings: bindings, args: args, result: result}}
	}
	// A call through a value.
	callee := ctx.transferValue(st, cc.Value)
	var plans []transferCallPlan
	unseen := len(callee.Points.Tokens) == 0
	for _, t := range callee.Points.Tokens {
		switch {
		case t == domain.TokenNil:
		case t == domain.TokenUnknown:
			unseen = true
		case e.Objects[t].Kind == domain.ObjectFunc:
			fn := e.Objects[t].Fn
			bindings := ctx.transferBindingsOf(st, int(t))
			if plan, ok := ctx.transferWrapperPlan(st, cc, fn, bindings, args, result); ok {
				plans = append(plans, plan)
			} else if !ctx.transferKnownCallee(fn) {
				unseen = true
			} else {
				e.ensureFunc(fn)
				plans = append(plans, transferCallPlan{
					kind: transferCallKnown, fn: fn, bindings: bindings, args: args, result: result,
				})
			}
		default:
			unseen = true
		}
	}
	if unseen {
		plans = append(plans, transferCallPlan{kind: transferCallUnseen, args: args, result: result})
	}
	if len(plans) == 0 {
		plans = append(plans, transferCallPlan{kind: transferCallUnseen, args: args, result: result})
	}
	return plans
}

// transferKnownCallee reports whether fn is a function the
// analysis summarizes: a literal, or a declared function or
// wrapper of the package being analyzed with a body to read. A
// function of another package is an unseen call.
func (ctx *fixpointContext) transferKnownCallee(fn *ssa.Function) bool {
	if fn.Parent() != nil {
		return true
	}
	return fn.Pkg != nil && ctx.fn.Pkg != nil && fn.Pkg == ctx.fn.Pkg &&
		len(fn.Blocks) > 0
}

// transferDeclaredPlan resolves a call of a declared function or method.
// ok is false when it is a function of the package, to be taken by
// functionSummary, or a wrapper of one.
func (ctx *fixpointContext) transferDeclaredPlan(st *domain.State, cc *ssa.CallCommon, fn *ssa.Function, tf *types.Func, args []domain.Value, result types.Type) (transferCallPlan, bool) {
	e := ctx.e
	api := zerologapi.Classify(tf)
	if api.Kind != zerologapi.KindOther || transferIsZerologFunc(tf) {
		plan := transferCallPlan{kind: transferCallZerolog, api: api, tf: tf, args: args, result: result}
		if api.Recv != zerologapi.TypeNone && len(args) > 0 {
			plan.recv, plan.hasRecv = ctx.transferResolveEmbedded(st, cc.Args[0], args[0], tf, api), true
			plan.recvVal = cc.Args[0]
			plan.args = args[1:]
			ctx.transferRecvAddrOf(st, &plan)
			if ptr, isPtr := types.Unalias(cc.Args[0].Type()).Underlying().(*types.Pointer); isPtr &&
				zerologapi.TypeOf(ptr.Elem()) == zerologapi.TypeLogger {
				plan.recvAddr = args[0]
				plan.recvAddrVal = cc.Args[0]
				plan.recvType = ptr.Elem()
			}
		}
		return plan, true
	}
	if zerologapi.MakesFreshContext(tf) {
		return transferCallPlan{kind: transferCallFreshContext, args: args, result: result}, true
	}
	if tf.Pkg() != nil && tf.Pkg().Path() == "context" {
		// A derived context is not fresh, whatever it derives
		// from, and the call writes nothing the domain keeps.
		return transferCallPlan{kind: transferCallDerivedContext, args: args, result: result}, true
	}
	if tf.Pkg() != nil && tf.Pkg().Path() == "sync" && (tf.Name() == "Get" || tf.Name() == "Put") &&
		tf.Signature().Recv() != nil && transferIsSyncPool(tf.Signature().Recv().Type()) {
		plan := transferCallPlan{kind: transferCallPool, tf: tf, args: args, result: result}
		if len(args) > 0 {
			plan.recv, plan.hasRecv, plan.recvVal = args[0], true, cc.Args[0]
			plan.args = args[1:]
		}
		return plan, true
	}
	if fn.Pkg != nil && ctx.fn.Pkg != nil && fn.Pkg == ctx.fn.Pkg && len(fn.Blocks) > 0 {
		e.ensureFunc(fn)
		return transferCallPlan{kind: transferCallKnown, fn: fn, args: args, result: result}, true
	}
	return transferCallPlan{kind: transferCallUnseen, args: args, result: result}, true
}

// transferIsZerologFunc reports whether tf is a function of zerolog or
// zerolog/log, whatever Classify says of it.
//
//declscope:shared // the transfer, used by summary, fixpoint and check
func transferIsZerologFunc(tf *types.Func) bool {
	return tf.Pkg() != nil &&
		(tf.Pkg().Path() == "github.com/rs/zerolog" || tf.Pkg().Path() == "github.com/rs/zerolog/log")
}

// transferIsSyncPool reports whether t is sync.Pool or a pointer to one.
func transferIsSyncPool(t types.Type) bool {
	if ptr, isPtr := types.Unalias(t).Underlying().(*types.Pointer); isPtr {
		t = ptr.Elem()
	}
	named, isNamed := types.Unalias(t).(*types.Named)
	return isNamed && named.Obj().Pkg() != nil &&
		named.Obj().Pkg().Path() == "sync" && named.Obj().Name() == "Pool"
}

// transferWrapperPlan resolves a call of a synthetic wrapper — a bound
// method, a method expression, a promoted method — whose target is
// a zerolog method, as that method. ok is false for a func literal
// and for a wrapper of a function of the package, which are taken
// by functionSummary.
func (ctx *fixpointContext) transferWrapperPlan(st *domain.State, cc *ssa.CallCommon, fn *ssa.Function, bindings, args []domain.Value, result types.Type) (transferCallPlan, bool) {
	if fn == nil || transferDeclaredSynthetic(fn) {
		return transferCallPlan{}, false
	}
	for _, b := range fn.Blocks {
		for _, instr := range b.Instrs {
			call, isCall := instr.(*ssa.Call)
			if !isCall {
				continue
			}
			callee := call.Call.StaticCallee()
			if callee == nil {
				continue
			}
			tf, isFunc := callee.Object().(*types.Func)
			if !isFunc {
				continue
			}
			api := zerologapi.Classify(tf)
			if api.Kind == zerologapi.KindOther && !transferIsZerologFunc(tf) {
				return transferCallPlan{}, false
			}
			plan := transferCallPlan{kind: transferCallZerolog, api: api, tf: tf, args: args, result: result}
			if api.Recv != zerologapi.TypeNone {
				// A bound method takes its receiver from its
				// bindings; a method expression, from its
				// first argument.
				if len(bindings) > 0 {
					plan.recv, plan.hasRecv = bindings[0], true
					plan.recv = ctx.transferResolveEmbeddedValue(st, plan.recv, tf, api)
					if mc, isClosure := cc.Value.(*ssa.MakeClosure); isClosure && len(mc.Bindings) > 0 {
						plan.recvVal = mc.Bindings[0]
						ctx.transferRecvAddrOf(st, &plan)
						if ptr, isPtr := types.Unalias(mc.Bindings[0].Type()).Underlying().(*types.Pointer); isPtr &&
							zerologapi.TypeOf(ptr.Elem()) == zerologapi.TypeLogger {
							// The binding is the address the
							// receiver is loaded from at the
							// call: a Logger pointer, or the
							// captured variable's address.
							plan.recvAddr = bindings[0]
							plan.recvType = ptr.Elem()
						}
					}
				} else if len(args) > 0 {
					plan.recv, plan.hasRecv = args[0], true
					plan.recvVal = cc.Args[0]
					plan.recv = ctx.transferResolveEmbedded(st, cc.Args[0], plan.recv, tf, api)
					plan.args = args[1:]
					ctx.transferRecvAddrOf(st, &plan)
				}
			}
			return plan, true
		}
	}
	return transferCallPlan{}, false
}

// transferResolveEmbedded is the receiver a method runs on, seen through
// the embedded fields that promote it to the type of recvVal.
func (ctx *fixpointContext) transferResolveEmbedded(st *domain.State, recvVal ssa.Value, recv domain.Value, tf *types.Func, api zerologapi.Method) domain.Value {
	if zerologapi.TypeOf(recvVal.Type()) == api.Recv {
		// A Logger or Context method may run on a pointer to the
		// value, as lc.Info() does for a local lc: the receiver
		// is what the pointer holds.
		if api.Recv != zerologapi.TypeEvent {
			if ptr, isPtr := types.Unalias(recvVal.Type()).Underlying().(*types.Pointer); isPtr {
				return ctx.transferLoad(st, recv, recvVal, ptr.Elem())
			}
		}
		return recv
	}
	obj, index, _ := types.LookupFieldOrMethod(recvVal.Type(), true, tf.Pkg(), tf.Name())
	if obj != tf || len(index) < 2 {
		return recv
	}
	cur, curType := recv, recvVal.Type()
	for _, field := range index[:len(index)-1] {
		if ptr, isPtr := types.Unalias(curType).Underlying().(*types.Pointer); isPtr {
			structType := ptr.Elem()
			addr := ctx.transferFieldAddr(st, cur, curType, field, types.NewPointer(domain.FieldTypes(structType)[field]))
			curType = domain.FieldTypes(structType)[field]
			cur = ctx.transferLoad(st, addr, nil, curType)
		} else {
			if f, ok := cur.Fields[field]; ok {
				cur = f.Clone()
			} else {
				cur = ctx.e.UnknownValue(domain.FieldTypes(curType)[field])
			}
			curType = domain.FieldTypes(curType)[field]
		}
	}
	return cur
}

// transferResolveEmbeddedValue is transferResolveEmbedded for a receiver held as a
// value, as a bound method's binding is: the embedded field is read
// from the struct value or through the pointer it holds.
func (ctx *fixpointContext) transferResolveEmbeddedValue(st *domain.State, recv domain.Value, tf *types.Func, api zerologapi.Method) domain.Value {
	// The binding's type is the receiver type of the wrapper,
	// which the value alone does not carry; a struct value holds
	// the embedded receiver in a field, and a pointer to a struct
	// holds it in a field cell. Either is found by looking for a
	// field whose value is of the receiver's zerolog type.
	for _, f := range recv.Fields {
		for _, t := range f.Points.Tokens {
			if t >= 0 && zerologapi.TypeOf(ctx.e.Objects[t].Typ) == api.Recv {
				return f.Clone()
			}
		}
	}
	return recv
}

// transferCallResultType is the type of a call's result, a tuple for
// several, or nil for none.
func transferCallResultType(cc *ssa.CallCommon) types.Type {
	results := cc.Signature().Results()
	switch results.Len() {
	case 0:
		return nil
	case 1:
		return results.At(0).Type()
	}
	return results
}

// transferCall transfers a call, go or defer statement. A defer is
// registered by transferRegisterDeferred, not here.
func (ctx *fixpointContext) transferCall(st *domain.State, instr ssa.Instruction, cc *ssa.CallCommon, mode transferCallMode) domain.Value {
	plans := ctx.transferResolveCall(st, cc)
	if len(plans) == 1 {
		return ctx.transferApplyPlan(st, instr, cc, plans[0], mode)
	}
	// Several callees may run: apply each to a clone and join.
	joined := st.Clone()
	result := domain.BottomValue()
	for _, plan := range plans {
		clone := st.Clone()
		val := ctx.transferApplyPlan(clone, instr, cc, plan, mode)
		result.JoinInto(val)
		// The values of the clone are the caller's; only its
		// cells, provenances, concurrent objects and deferred
		// calls join back.
		clone.Vals = nil
		joined.JoinInto(&ctx.e.Table, clone, true)
	}
	st.Cells, st.Prov, st.Concurrent, st.Deferred = joined.Cells, joined.Prov, joined.Concurrent, joined.Deferred
	st.MustCells, st.MustProv = joined.MustCells, joined.MustProv
	st.MustID, st.MustShared = joined.MustID, true
	joined.MustShared = true
	st.WeakCells, st.WeakProv = joined.WeakCells, joined.WeakProv
	st.WeakID, st.WeakShared = joined.WeakID, true
	joined.WeakShared = true
	return result
}

// transferApplyPlan applies one resolved call in state st.
func (ctx *fixpointContext) transferApplyPlan(st *domain.State, instr ssa.Instruction, cc *ssa.CallCommon, plan transferCallPlan, mode transferCallMode) domain.Value {
	e := ctx.e
	switch plan.kind {
	case transferCallKnown:
		e.recordCallEdge(ctx.fn, plan.fn)
		if mode == transferModeGo || mode == transferModeDefer {
			made := false
			for obj := range e.closureCreations {
				if e.Objects[obj].Fn == plan.fn {
					e.markEscaped(obj)
					made = true
				}
			}
			if !made && plan.fn.Parent() != nil {
				// A literal with no captures is called
				// directly, with no MakeClosure to record
				// its creation: record it here, so the
				// return state joins its entry.
				obj := e.funcObj(plan.fn)
				e.markEscaped(obj)
				creation := ctx.transferCreationState(st, obj)
				if cur, ok := e.closureCreations[obj]; ok {
					cur.JoinInto(&e.Table, creation, true)
				} else {
					e.closureCreations[obj] = creation
				}
			}
		}
		if e.summaryJoinEntry(plan.fn, st, plan.args, plan.bindings) {
			e.dirty = true
		}
		if mode == transferModeGo {
			for obj := range e.transferReachableObjects(st, append(summaryCloneValues(plan.args), plan.bindings...), false, false, nil, 0) {
				st.Concurrent[obj] = true
			}
			ctx.transferApplyInterference(st, plan.fn)
			return ctx.transferUnknownResult(instr, plan.result)
		}
		result := ctx.applySummary(st, plan.fn, cc.Args)
		// The summary's writes are this block's writes too.
		if sum := e.summaries[plan.fn]; sum != nil {
			for cell := range sum.mayCells {
				ctx.writes.cells[cell] = true
				if e.writtenCells[ctx.fn] == nil {
					e.writtenCells[ctx.fn] = make(map[domain.Cell]bool)
				}
				e.writtenCells[ctx.fn][cell] = true
			}
			for obj := range sum.mayProv {
				ctx.writes.prov[obj] = true
			}
		}
		return result
	case transferCallZerolog:
		return ctx.transferZerolog(st, instr, cc, plan, mode)
	case transferCallFreshContext:
		return domain.Value{Fresh: domain.FreshOnly, Points: domain.PointsTo{Tokens: []domain.Token{domain.TokenUnknown}}}
	case transferCallDerivedContext:
		for _, arg := range plan.args {
			ctx.transferEscapeFuncs(st, arg)
		}
		return domain.Value{Fresh: domain.OtherOnly, Points: domain.PointsTo{Tokens: []domain.Token{domain.TokenUnknown}}}
	case transferCallPool:
		return ctx.transferPool(st, instr, plan)
	case transferCallBuiltin:
		return ctx.transferBuiltin(st, instr, cc, plan)
	default: // transferCallUnseen
		ctx.transferHavoc(st, plan)
		if mode == transferModeGo {
			for obj := range e.transferReachableObjects(st, plan.args, false, false, nil, 0) {
				st.Concurrent[obj] = true
			}
		}
		return ctx.transferUnknownResult(instr, plan.result)
	}
}

// transferRegisterDeferred registers a defer statement in st. Its arguments
// are evaluated now; it runs at each return after it.
func (ctx *fixpointContext) transferRegisterDeferred(st *domain.State, instr ssa.Instruction, cc *ssa.CallCommon) {
	action := &deferredSummaryAction{pos: cc.Pos(), cc: cc}
	for _, plan := range ctx.transferResolveCall(st, cc) {
		action.plans = append(action.plans, plan.clone())
	}
	if existing, ok := st.Deferred[instr]; ok {
		existing.JoinInto(action)
	} else {
		st.Deferred[instr] = action
	}
	var roots []domain.Value
	for _, plan := range action.plans {
		roots = append(roots, plan.recv, plan.recvAddr)
		roots = append(roots, plan.args...)
		roots = append(roots, plan.bindings...)
	}
	seenState := ctx.transferFilteredState(st, roots)
	if seen, ok := ctx.e.deferredSeen[instr]; ok {
		seen.state.JoinInto(&ctx.e.Table, seenState, true)
		seen.action.JoinInto(action)
	} else {
		ctx.e.deferredSeen[instr] = &summaryDeferredSeen{fn: ctx.fn, action: action.Clone().(*deferredSummaryAction), state: seenState}
	}
}

// transferApplyDeferredAction applies one deferred call at a return, in
// state st.
//
//declscope:shared // the transfer, used by summary, fixpoint and check
func (ctx *fixpointContext) transferApplyDeferredAction(st *domain.State, d *deferredSummaryAction) {
	for _, plan := range d.plans {
		ctx.transferApplyPlan(st, nil, d.cc, plan.clone(), transferModeDefer)
	}
}

// transferHavoc is what an unseen call does to what it can reach: the
// objects and cells passed to it, and through them transitively,
// join unknown, and a func literal passed to it escapes. Only the
// cells the state already holds join unknown, plus the base cell
// of each reachable object: a field cell no store or load has
// materialized still holds its initial unknown value when it is
// first read, and materializing every field of every reachable
// object is what made entry states grow without bound on the
// corpus.
func (ctx *fixpointContext) transferHavoc(st *domain.State, plan transferCallPlan) {
	// What an unseen call may write is not bounded by the cells
	// it names, so no guarded fact survives it.
	st.ClearMust()
	e := ctx.e
	roots := summaryCloneValues(plan.args)
	if plan.hasRecv {
		roots = append(roots, plan.recv)
	}
	for _, root := range roots {
		ctx.transferEscapeFuncs(st, root)
	}
	reachable := e.transferReachableObjects(st, roots, false, false, nil, 0)
	for obj := range reachable {
		// A func literal in a cell it can reach escapes too, as
		// the address of a func variable passed to it does.
		for _, cell := range e.cellsByObj[obj] {
			if val, ok := st.Cells[cell]; ok {
				ctx.transferEscapeFuncs(st, val)
			}
		}
	}
	for obj := range reachable {
		o := e.Objects[obj]
		if !e.RelevantType(o.Typ) {
			continue
		}
		// An event is a pointer: what reaches it may change it
		// in place. A Logger or Context is a value: a copy
		// passed on or stored in a global carries its
		// provenance with it, and changing another copy does
		// not change this one. Joining unknown into it made a
		// global field replaced with a Logger with ctx report
		// at its read back, through the must-write fact that
		// held the stored value.
		if o.Kind == domain.ObjectEvent || o.Unknown && transferHavocProvType(o.Typ) {
			ctx.transferWriteProv(st, obj, domain.ProvUnknown, false)
		}
		st.Concurrent[obj] = true
		var cells []domain.Cell
		for _, cell := range e.cellsByObj[obj] {
			if _, ok := st.Cells[cell]; ok {
				cells = append(cells, cell)
			}
		}
		base := e.transferCellOfAddr(obj)
		hasBase := false
		for _, cell := range cells {
			if cell == base {
				hasBase = true
				break
			}
		}
		if !hasBase {
			cells = append(cells, base)
		}
		// The cells it may write join unknown.
		for _, cell := range cells {
			typ := e.CellTypes[cell]
			if typ == nil {
				typ = transferHavocCellType(o)
			}
			if !e.RelevantType(typ) {
				continue
			}
			e.registerCell(cell)
			unknown := e.UnknownValue(typ)
			joined := st.Cells[cell].Clone()
			joined.JoinInto(unknown)
			st.Cells[cell] = joined
			key := domain.WeakKey{TypeKey: e.Objects[cell.Obj].TypeKey, Path: cell.Path}
			st.WeakCellWrite(key, cell.Obj, unknown)
			ctx.writes.recordWeakCell(key, cell.Obj)
			ctx.writes.cells[cell] = true
			if e.writtenCells[ctx.fn] == nil {
				e.writtenCells[ctx.fn] = make(map[domain.Cell]bool)
			}
			e.writtenCells[ctx.fn][cell] = true
		}
	}
}

// transferHavocProvType reports whether an unknown object of type
// typ is one an unseen call may change in place: a pointer or an
// interface holding one, not a Logger or Context value copy.
func transferHavocProvType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	switch typ.Underlying().(type) {
	case *types.Pointer, *types.Interface:
		return true
	}
	return false
}

// transferHavocCellType is the type of the base cell of an object
// whose cell type no store or load has recorded.
func transferHavocCellType(o domain.Object) types.Type {
	if o.Typ == nil {
		return types.Typ[types.UnsafePointer]
	}
	switch u := o.Typ.Underlying().(type) {
	case *types.Pointer:
		return u.Elem()
	case *types.Slice:
		return u.Elem()
	case *types.Map:
		return u.Elem()
	case *types.Chan:
		return u.Elem()
	}
	return o.Typ
}

// transferPool transfers sync.Pool Get and Put: the pool is a cell,
// its New function a summary applied at Get.
func (ctx *fixpointContext) transferPool(st *domain.State, instr ssa.Instruction, plan transferCallPlan) domain.Value {
	e := ctx.e
	result := domain.BottomValue()
	for _, t := range plan.recv.Points.Tokens {
		if t < 0 {
			result.JoinInto(ctx.transferUnknownResult(instr, plan.result))
			continue
		}
		base := e.transferCellOfAddr(int(t))
		cell := domain.Cell{Obj: base.Obj, Path: domain.FieldPath(base.Path, "pool")}
		if plan.tf.Name() == "Put" {
			if len(plan.args) > 0 {
				ctx.transferStoreCell(st, cell, plan.args[0], types.Universe.Lookup("any").Type(), false, true)
				ctx.transferEscapeFuncs(st, plan.args[0])
			}
			continue
		}
		// Get reads the cell, and what New makes. A New the
		// analysis did not see stored may make anything, so
		// its result is unknown.
		result.JoinInto(ctx.transferLoadCell(st, cell, plan.result))
		if newVal, ok := ctx.transferPoolNew(st, int(t)); !ok {
			result.JoinInto(ctx.transferUnknownResult(instr, plan.result))
		} else {
			for _, nt := range newVal.Points.Tokens {
				if nt == domain.TokenUnknown || nt >= 0 && e.Objects[nt].Kind != domain.ObjectFunc {
					// A New the analysis cannot see
					// may make anything.
					result.JoinInto(ctx.transferUnknownResult(instr, plan.result))
				}
				if nt >= 0 && e.Objects[nt].Kind == domain.ObjectFunc {
					fn := e.Objects[nt].Fn
					bindings := ctx.transferBindingsOf(st, int(nt))
					if e.summaryJoinEntry(fn, st, nil, bindings) {
						e.dirty = true
					}
					result.JoinInto(ctx.applySummary(st, fn, nil))
				}
			}
		}
	}
	if len(plan.recv.Points.Tokens) == 0 {
		return ctx.transferUnknownResult(instr, plan.result)
	}
	return result
}

// transferPoolNew is the New function held in a pool domain.Object, if the
// analysis saw it stored there.
func (ctx *fixpointContext) transferPoolNew(st *domain.State, obj int) (domain.Value, bool) {
	e := ctx.e
	base := e.transferCellOfAddr(obj)
	typ := e.Objects[obj].Typ
	if ptr, isPtr := types.Unalias(typ).Underlying().(*types.Pointer); isPtr {
		typ = ptr.Elem()
	}
	if domain.IsComposite(typ) && zerologapi.TypeOf(typ) == zerologapi.TypeNone {
		// sync.Pool is a struct; find its New field.
		if styp, isStruct := types.Unalias(typ).Underlying().(*types.Struct); isStruct {
			for i := range styp.NumFields() {
				if styp.Field(i).Name() == "New" {
					cell := domain.Cell{Obj: base.Obj, Path: domain.FieldPath(base.Path, strconv.Itoa(i))}
					if _, ok := st.Cells[cell]; ok {
						return ctx.transferLoadCell(st, cell, styp.Field(i).Type()), true
					}
					return domain.Value{}, false
				}
			}
		}
	}
	return domain.Value{}, false
}

// transferBuiltin transfers a builtin call.
func (ctx *fixpointContext) transferBuiltin(st *domain.State, instr ssa.Instruction, cc *ssa.CallCommon, plan transferCallPlan) domain.Value {
	e := ctx.e
	switch plan.builtin {
	case "append":
		if len(plan.args) == 0 {
			return ctx.transferUnknownResult(instr, plan.result)
		}
		slice := plan.args[0].Clone()
		elem := plan.result.Underlying().(*types.Slice).Elem()
		// Appending to a nil or unknown slice makes a new one.
		needsNew := len(slice.Points.Tokens) == 0
		for _, t := range slice.Points.Tokens {
			if t < 0 {
				needsNew = true
			}
		}
		if needsNew && instr != nil {
			obj := e.SiteObj(instr, domain.ObjectCell, plan.result, ctx.transferLoopSite(instr))
			ctx.transferInitCell(st, domain.Cell{Obj: obj, Path: "*"}, elem, -1)
			slice.AddToken(domain.Token(obj))
		}
		for _, arg := range plan.args[1:] {
			if len(plan.args) == 2 && types.Identical(cc.Args[1].Type(), plan.result) {
				// append(s, elems...) stores what the slice holds.
				ctx.transferStoreElem(st, slice, ctx.transferLoadElem(st, arg, elem), elem)
			} else {
				ctx.transferStoreElem(st, slice, arg, elem)
			}
		}
		return slice
	case "copy":
		if len(plan.args) == 2 {
			elem := cc.Args[0].Type().Underlying().(*types.Slice).Elem()
			ctx.transferStoreElem(st, plan.args[0], ctx.transferLoadElem(st, plan.args[1], elem), elem)
		}
		return domain.Value{}
	case "clear":
		if len(plan.args) == 1 {
			for _, t := range plan.args[0].Points.Tokens {
				if t >= 0 {
					cell := domain.Cell{Obj: int(t), Path: "*"}
					if typ := e.CellTypes[cell]; typ != nil {
						ctx.transferStoreCell(st, cell, e.ZeroValue(typ, -1), typ, false, true)
					}
				}
			}
		}
		return domain.Value{}
	case "delete", "close", "len", "cap", "real", "imag", "complex", "min", "max":
		return domain.Value{}
	case "print", "println":
		for _, arg := range plan.args {
			ctx.transferEscapeFuncs(st, arg)
		}
		return domain.Value{}
	case "recover":
		return ctx.transferUnknownResult(instr, plan.result)
	default:
		ctx.transferHavoc(st, plan)
		return ctx.transferUnknownResult(instr, plan.result)
	}
}
