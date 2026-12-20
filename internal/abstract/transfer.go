package abstract

import (
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"sort"
	"strconv"

	"golang.org/x/tools/go/ssa"

	"github.com/mpyw/zerologlintctx/internal/zerologapi"
)

// transferBlock transfers one block from its entry state. It
// returns the state at the end of the block and the state on each
// successor edge.
//
//declscope:shared // fixpoint.go use it across the abstract interpretation
func (ctx *fixpointContext) transferBlock(in *domainState, edges map[[2]int]*domainState) (*domainState, map[*ssa.BasicBlock]*domainState) {
	b := ctx.block
	st := in.clone()
	// Prune values that are not live into the block.
	for v := range st.vals {
		if !ctx.info.liveIn[b.Index][v] {
			delete(st.vals, v)
		}
	}
	// Phis take the join of their edges.
	for _, instr := range b.Instrs {
		phi, isPhi := instr.(*ssa.Phi)
		if !isPhi {
			break
		}
		val := domainBottomValue()
		for i, pred := range b.Preds {
			edge := edges[[2]int{pred.Index, b.Index}]
			if edge == nil || edge.bottom || i >= len(phi.Edges) {
				continue
			}
			val.joinInto(ctx.transferValue(edge, phi.Edges[i]))
		}
		if ctx.e.domainKeepType(phi.Type()) {
			st.vals[phi] = val
		}
	}
	succs := make(map[*ssa.BasicBlock]*domainState)
	var out *domainState
	for _, instr := range b.Instrs {
		if _, isPhi := instr.(*ssa.Phi); isPhi {
			continue
		}
		// Prune values that are not live before the instruction,
		// so a dead reference does not count as keeping an domainObject.
		if live := ctx.info.liveBefore[instr]; live != nil {
			for v := range st.vals {
				if !live[v] {
					delete(st.vals, v)
				}
			}
		}
		switch instr := instr.(type) {
		case *ssa.Jump:
			succs[b.Succs[0]] = st.clone()
			out = st
		case *ssa.If:
			out = st
			for i, succ := range b.Succs {
				if edge := ctx.transferIfEdge(st, instr, i); edge != nil {
					succs[succ] = edge
				}
			}
		case *ssa.Return:
			ctx.transferReturn(st, instr)
			out = st
		case *ssa.Panic:
			// Deferred calls at a panic point are not modeled:
			// they are applied at returns only.
			out = st
		default:
			ctx.transferInstruction(st, instr)
			out = st
		}
	}
	return out, succs
}

// transferIfEdge is the state on successor i of an If, or nil when no run
// takes that edge: a branch on a constant, refined by a nil check.
func (ctx *fixpointContext) transferIfEdge(st *domainState, instr *ssa.If, i int) *domainState {
	if cond, ok := transferConstBool(ctx, st, instr.Cond); ok {
		if (i == 0) != cond {
			return nil
		}
		return st.clone()
	}
	edge := st.clone()
	// Nil refinement: on the edge where v != nil holds, nil is
	// removed from what v may hold; where v == nil holds, v holds
	// only nil. That is #447.
	if v, isNilCheck, negated := transferNilCheck(instr.Cond); isNilCheck {
		holds := (i == 0) != negated // v == nil holds on this edge
		if val, ok := edge.vals[v]; ok {
			if holds {
				if !val.hasToken(domainTokenNil) && len(val.points.tokens) > 0 {
					return nil // v cannot be nil here
				}
				val.points.tokens = []domainToken{domainTokenNil}
			} else {
				val = val.withoutToken(domainTokenNil)
				if len(val.points.tokens) == 0 {
					return nil // v is nil on every run here
				}
			}
			edge.vals[v] = val
		}
	}
	return edge
}

// transferNilCheck recognizes v == nil and v != nil.
func transferNilCheck(cond ssa.Value) (v ssa.Value, ok, negated bool) {
	bin, isBin := cond.(*ssa.BinOp)
	if !isBin || bin.Op != token.EQL && bin.Op != token.NEQ {
		return nil, false, false
	}
	for _, pair := range [][2]ssa.Value{{bin.X, bin.Y}, {bin.Y, bin.X}} {
		if c, isConst := pair[1].(*ssa.Const); isConst && c.Value == nil {
			return pair[0], true, bin.Op == token.NEQ
		}
	}
	return nil, false, false
}

// transferConstBool is the value of cond when it is a constant, or a
// comparison of two constants.
func transferConstBool(ctx *fixpointContext, st *domainState, cond ssa.Value) (bool, bool) {
	switch cond := cond.(type) {
	case *ssa.Const:
		if cond.Value != nil && cond.Value.Kind() == constant.Bool {
			return constant.BoolVal(cond.Value), true
		}
	case *ssa.BinOp:
		x, xConst := cond.X.(*ssa.Const)
		y, yConst := cond.Y.(*ssa.Const)
		if xConst && yConst && x.Value != nil && y.Value != nil {
			switch x.Value.Kind() {
			case constant.Bool, constant.String, constant.Int, constant.Float:
				if x.Value.Kind() == y.Value.Kind() {
					return constant.Compare(x.Value, cond.Op, y.Value), true
				}
			}
		}
		// A value the state knows is one constant.
		if val, ok := st.vals[cond]; ok && val.constant.has {
			return val.constant.str == "true", true
		}
	}
	return false, false
}

// transferFilteredState is st kept to what roots reach: the cells
// and provenances of reachable objects, the weak layer shared,
// and no values or deferred calls. A creation state, a deferred
// registration and a go check are kept in this form, so keeping
// one does not clone the whole state of its function.
func (ctx *fixpointContext) transferFilteredState(st *domainState, roots []domainValue) *domainState {
	e := ctx.e
	out := domainNewState()
	reachable := e.transferReachableObjects(st, roots, false, nil, 0)
	for obj := range reachable {
		for _, cell := range e.cellsByObj[obj] {
			if val, ok := st.cells[cell]; ok {
				out.cells[cell] = val
			}
		}
		if prov, ok := st.prov[obj]; ok {
			out.prov[obj] = prov
		}
		if st.concurrent[obj] {
			out.concurrent[obj] = true
		}
	}
	out.weakCells, out.weakProv = st.weakCells, st.weakProv
	out.weakID, out.weakShared = st.weakID, true
	st.weakShared = true
	return out
}

// transferCreationState is the state a closure creation keeps:
// its binding cells and what they reach.
func (ctx *fixpointContext) transferCreationState(st *domainState, obj int) *domainState {
	bindings := ctx.transferBindingsOf(st, obj)
	out := ctx.transferFilteredState(st, bindings)
	fn := ctx.e.objects[obj].fn
	if fn != nil {
		for i := range fn.FreeVars {
			cell := domainCell{obj: obj, path: "bind" + strconv.Itoa(i)}
			if val, ok := st.cells[cell]; ok {
				out.cells[cell] = val
				ctx.e.registerCell(cell)
			}
		}
	}
	return out
}

// transferReturn applies the deferred calls registered in st, in
// reverse order of their defer statements, and records the return.
func (ctx *fixpointContext) transferReturn(st *domainState, instr *ssa.Return) {
	ctx.transferApplyDeferred(st)
	ctx.transferJoinEscapedAtReturn(st)
	// The return state is kept to the cells this function has
	// written, the provenances, and the weak layer shared: its
	// summary exit and the global state read no more, and a go
	// verdict at the return reloads its receiver from a cell the
	// function wrote or from the entry state it still holds in
	// the block states. Values and deferred calls are dropped.
	retState := domainNewState()
	for cell := range ctx.e.writtenCells[ctx.fn] {
		if val, ok := st.cells[cell]; ok {
			retState.cells[cell] = val
		}
	}
	for cell, val := range st.cells {
		if ctx.e.objects[cell.obj].global {
			retState.cells[cell] = val
		}
	}
	for _, check := range ctx.goChecks {
		roots := []domainValue{check.plan.recv, check.plan.recvAddr}
		roots = append(roots, check.plan.args...)
		for obj := range ctx.e.transferReachableObjects(st, roots, false, nil, 0) {
			for _, cell := range ctx.e.cellsByObj[obj] {
				if val, ok := st.cells[cell]; ok {
					retState.cells[cell] = val
				}
			}
		}
	}
	for obj, prov := range st.prov {
		retState.prov[obj] = prov
	}
	for obj := range st.concurrent {
		retState.concurrent[obj] = true
	}
	retState.weakCells, retState.weakProv = st.weakCells, st.weakProv
	retState.weakID, retState.weakShared = st.weakID, true
	st.weakShared = true
	ctx.returnStates = append(ctx.returnStates, retState)
	if len(instr.Results) > 0 {
		var ret domainValue
		if len(instr.Results) == 1 {
			ret = ctx.transferValue(st, instr.Results[0])
		} else {
			ret = domainValue{fields: make(map[int]*domainValue)}
			for i, result := range instr.Results {
				f := ctx.transferValue(st, result)
				ret.fields[i] = &f
			}
		}
		if ctx.hasRet {
			joined := ctx.ret.clone()
			joined.joinInto(ret)
			ctx.ret = joined
		} else {
			ctx.ret, ctx.hasRet = ret, true
		}
		// A returned func literal escapes.
		for _, result := range instr.Results {
			ctx.transferEscapeFuncs(st, ctx.transferValue(st, result))
		}
	}
}

// transferJoinEscapedAtReturn joins the return state into the entry of
// every escaped literal made in this function: a goroutine or a
// deferred call may run after any later store, so what it reads
// is joined over the go or defer point and the returns. Only the
// cells and provenances join; its parameters were given at the
// call, or are unknown when it escaped uncalled.
func (ctx *fixpointContext) transferJoinEscapedAtReturn(st *domainState) {
	e := ctx.e
	for obj := range e.escaped {
		_, ok := e.closureCreations[obj]
		if !ok {
			continue
		}
		// Only literals made in this function.
		if e.objects[obj].siteFn != ctx.fn {
			continue
		}
		fn := e.objects[obj].fn
		if fn == nil {
			continue
		}
		bindings := ctx.transferBindingsOf(st, obj)
		entry := e.entries[fn]
		if entry == nil || entry.bottom {
			args := make([]domainValue, len(fn.Params))
			for i, param := range fn.Params {
				args[i] = e.domainUnknownOriginValue(param.Type(), fmt.Sprintf("param:%p", param), true, fn)
			}
			if e.summaryJoinEntry(fn, st, args, bindings) {
				e.dirty = true
			}
			continue
		}
		// Join cells/prov/concurrent and bindings, keeping the
		// parameters the call gave it.
		params := make([]domainValue, len(fn.Params))
		for i, param := range fn.Params {
			if val, ok := entry.vals[param]; ok {
				params[i] = val.clone()
			} else {
				params[i] = e.domainUnknownOriginValue(param.Type(), fmt.Sprintf("param:%p", param), true, fn)
			}
		}
		if e.summaryJoinEntry(fn, st, params, bindings) {
			e.dirty = true
		}
	}
}

// transferApplyDeferred applies every deferred call registered in st.
func (ctx *fixpointContext) transferApplyDeferred(st *domainState) {
	if len(st.deferred) == 0 {
		return
	}
	type registration struct {
		instr  ssa.Instruction
		action *deferredSummaryAction
	}
	actions := make([]registration, 0, len(st.deferred))
	for instr, d := range st.deferred {
		actions = append(actions, registration{instr, d})
	}
	sort.Slice(actions, func(i, j int) bool { return actions[i].action.pos > actions[j].action.pos })
	for _, reg := range actions {
		ctx.e.deferredJudged[reg.instr] = true
		ctx.deferredInstr = reg.instr
		ctx.transferApplyDeferredAction(st, reg.action)
	}
	ctx.deferredInstr = nil
}

// value is the abstract value of v in st.
func (ctx *fixpointContext) transferValue(st *domainState, v ssa.Value) domainValue {
	if v == nil {
		return domainValue{}
	}
	if val, ok := st.vals[v]; ok {
		return val.clone()
	}
	switch v := v.(type) {
	case *ssa.Const:
		return transferConstValue(v)
	case *ssa.Global:
		return domainObjectValue(ctx.e.globalObj(v))
	case *ssa.Function:
		obj := ctx.e.funcObj(v)
		if v.Parent() == ctx.fn {
			// A literal with no captures has no MakeClosure
			// to record its creation: record it where its
			// value materializes, so a literal that is
			// never called is still judged.
			ctx.e.recordCallEdge(ctx.fn, v)
			creation := ctx.transferCreationState(st, obj)
			if cur, ok := ctx.e.closureCreations[obj]; ok {
				cur.joinInto(ctx.e, creation, true)
			} else {
				ctx.e.closureCreations[obj] = creation
			}
		}
		return domainObjectValue(obj)
	case *ssa.Builtin:
		return domainTokenValue(domainTokenUnknown)
	}
	return ctx.transferUnknownOfValue(v)
}

// transferValueOf is the abstract value of v in st, recomputed
// through a load or a field address when v itself is no longer
// live in st: the address a load read is not kept live by the
// load, but the cell it read is what a strong update asks about.
func (ctx *fixpointContext) transferValueOf(st *domainState, v ssa.Value) domainValue {
	if val, ok := st.vals[v]; ok {
		return val
	}
	switch v := v.(type) {
	case *ssa.UnOp:
		if v.Op == token.MUL {
			return ctx.transferLoad(st, ctx.transferValueOf(st, v.X), v.Type())
		}
	case *ssa.FieldAddr:
		return ctx.transferFieldAddr(st, ctx.transferValueOf(st, v.X), v.X.Type(), v.Field, v.Type())
	case *ssa.IndexAddr:
		index := ctx.transferIndexPath(st, v.Index)
		return ctx.transferElemAddr(st, ctx.transferValueOf(st, v.X), v.X.Type(), index, v.Type())
	}
	return ctx.transferValue(st, v)
}

// transferUnknownOfValue is the unknown value of v, from the origin
// v itself is: a parameter or free variable is one instance, an
// instruction outside a loop makes one instance an activation, and
// one in a loop summarizes the iterations.
func (ctx *fixpointContext) transferUnknownOfValue(v ssa.Value) domainValue {
	switch v.(type) {
	case *ssa.Parameter, *ssa.FreeVar:
		return ctx.e.domainUnknownOriginValue(v.Type(), fmt.Sprintf("param:%p", v), true, v.Parent())
	}
	single := true
	if instr, isInstr := v.(ssa.Instruction); isInstr && instr.Block() != nil &&
		ctx.info != nil && instr.Parent() == ctx.fn {
		single = !ctx.info.loopBlock[instr.Block().Index]
	}
	return ctx.e.domainUnknownOriginValue(v.Type(), fmt.Sprintf("value:%p", v), single, v.Parent())
}

// transferUnknownResult is the unknown result of a call the
// analysis cannot see, from the origin that call is: one instance
// outside a loop, a summary of the iterations inside one. A nil
// instruction, a deferred call applied at a return with no site,
// gives the generic unknown object of the type.
func (ctx *fixpointContext) transferUnknownResult(instr ssa.Instruction, typ types.Type) domainValue {
	if typ == nil {
		return domainValue{}
	}
	if instr == nil {
		instr = ctx.deferredInstr
	}
	if instr == nil {
		return ctx.e.domainUnknownValue(typ)
	}
	return ctx.e.domainUnknownOriginValue(typ, fmt.Sprintf("call:%p", instr),
		!ctx.transferLoopSite(instr), instr.Parent())
}

// transferRetypeValue is val read as a value of type typ, after a
// conversion or a type assertion. A token whose object is of typ,
// or of a type assignable to typ as an event is to an interface it
// implements, keeps its object. Any other token — an interface
// origin asserted to a pointer type, a pointer converted to a
// named type of the same underlying — is replaced by the unknown
// object of this instruction and typ, so may-alias is only ever
// between objects of one type and a weak write is never keyed by a
// type the object is not of.
func (ctx *fixpointContext) transferRetypeValue(instr ssa.Instruction, val domainValue, typ types.Type) domainValue {
	if len(val.points.tokens) == 0 || domainIsComposite(typ) {
		return val
	}
	out := domainValue{fresh: val.fresh, fields: val.fields}
	for _, t := range val.points.tokens {
		switch {
		case t == domainTokenNil:
			out.addToken(t)
		case t == domainTokenUnknown:
			out.joinInto(ctx.transferUnknownResult(instr, typ))
		case types.Identical(ctx.e.objects[t].typ, typ) ||
			types.AssignableTo(ctx.e.objects[t].typ, typ):
			out.addToken(t)
		default:
			out.joinInto(ctx.transferUnknownResult(instr, typ))
		}
	}
	return out
}

// transferWriteProv writes prov to the provenance of obj in st:
// replaced where replace holds, joined otherwise, and weak-written
// into the may-alias objects of its type either way, by obj as
// writer. Making an object is not a write and does not go through
// here.
func (ctx *fixpointContext) transferWriteProv(st *domainState, obj int, prov domainProv, replace bool) {
	if zerologapi.TypeOf(ctx.e.objects[obj].typ) == zerologapi.TypeNone {
		// Provenance is a zerolog object's state; a write to
		// any other object is havoc of its cells, not of a
		// provenance nothing reads.
		return
	}
	if replace {
		st.prov[obj] = prov
	} else {
		st.prov[obj] = ctx.e.domainOwnProvOf(st, obj) | prov
	}
	st.domainWeakProvWrite(ctx.e.objects[obj].typeKey, obj, prov)
	ctx.writes.prov[obj] = true
	ctx.writes.recordWeakProv(ctx.e.objects[obj].typeKey, obj)
}

// transferConstValue is the abstract value of a constant.
func transferConstValue(c *ssa.Const) domainValue {
	if c.Value == nil {
		v := domainTokenValue(domainTokenNil)
		if zerologapi.IsContextType(c.Type()) {
			v.fresh = domainOtherOnly
		}
		return v
	}
	v := domainValue{constant: domainConst{str: c.Value.String(), has: true}}
	if c.Value.Kind() == constant.Int {
		if n, ok := constant.Int64Val(c.Value); ok {
			v.constant.num = n
		} else {
			v.constant.has = false
		}
	}
	if c.Value.Kind() == constant.Bool {
		v.constant.str = strconv.FormatBool(constant.BoolVal(c.Value))
	}
	return v
}

// transferSetResult records the result of instr in st.
func (ctx *fixpointContext) transferSetResult(st *domainState, instr ssa.Instruction, val domainValue) {
	if v, isValue := instr.(ssa.Value); isValue && ctx.e.domainKeepType(v.Type()) {
		st.vals[v] = val
	}
}

// transferLoopSite reports whether instr is in a loop of its function.
func (ctx *fixpointContext) transferLoopSite(instr ssa.Instruction) bool {
	if ctx.info == nil || ctx.block == nil {
		return true
	}
	return ctx.info.loopBlock[ctx.block.Index]
}

// transfer transfers one instruction that is not a terminator.
func (ctx *fixpointContext) transferInstruction(st *domainState, instr ssa.Instruction) {
	e := ctx.e
	switch instr := instr.(type) {
	case *ssa.Alloc:
		elem := instr.Type().Underlying().(*types.Pointer).Elem()
		if !e.domainKeepType(elem) {
			ctx.transferSetResult(st, instr, domainValue{})
			return
		}
		obj := e.siteObj(instr, domainObjectCell, instr.Type(), ctx.transferLoopSite(instr))
		ctx.transferInitCell(st, domainCell{obj: obj}, elem, obj)
		ctx.transferSetResult(st, instr, domainObjectValue(obj))
	case *ssa.MakeSlice:
		if !e.domainRelevantType(instr.Type()) {
			ctx.transferSetResult(st, instr, domainValue{})
			return
		}
		obj := e.siteObj(instr, domainObjectCell, instr.Type(), ctx.transferLoopSite(instr))
		ctx.transferInitCell(st, domainCell{obj: obj, path: "*"}, instr.Type().Underlying().(*types.Slice).Elem(), -1)
		ctx.transferSetResult(st, instr, domainObjectValue(obj))
	case *ssa.MakeMap:
		if !e.domainRelevantType(instr.Type()) {
			ctx.transferSetResult(st, instr, domainValue{})
			return
		}
		obj := e.siteObj(instr, domainObjectCell, instr.Type(), ctx.transferLoopSite(instr))
		ctx.transferInitCell(st, domainCell{obj: obj, path: "*"}, instr.Type().Underlying().(*types.Map).Elem(), -1)
		ctx.transferSetResult(st, instr, domainObjectValue(obj))
	case *ssa.MakeChan:
		if !e.domainRelevantType(instr.Type()) {
			ctx.transferSetResult(st, instr, domainValue{})
			return
		}
		obj := e.siteObj(instr, domainObjectCell, instr.Type(), ctx.transferLoopSite(instr))
		ctx.transferInitCell(st, domainCell{obj: obj, path: "*"}, instr.Type().Underlying().(*types.Chan).Elem(), -1)
		ctx.transferSetResult(st, instr, domainObjectValue(obj))
	case *ssa.MakeClosure:
		fn := instr.Fn.(*ssa.Function)
		e.recordCallEdge(ctx.fn, fn)
		obj := e.closureObj(instr, fn, ctx.transferLoopSite(instr))
		for i, binding := range instr.Bindings {
			cell := domainCell{obj: obj, path: "bind" + strconv.Itoa(i)}
			e.cellTypes[cell] = binding.Type()
			ctx.transferStoreCell(st, cell, ctx.transferValue(st, binding), binding.Type(), true, false)
		}
		creation := ctx.transferCreationState(st, obj)
		if cur, ok := e.closureCreations[obj]; ok {
			cur.joinInto(e, creation, true)
		} else {
			e.closureCreations[obj] = creation
		}
		ctx.transferSetResult(st, instr, domainObjectValue(obj))
	case *ssa.MakeInterface, *ssa.ChangeInterface, *ssa.ChangeType,
		*ssa.Convert, *ssa.MultiConvert, *ssa.SliceToArrayPointer:
		x := instr.Operands(nil)[0]
		val := ctx.transferValue(st, *x)
		if v, isValue := instr.(ssa.Value); isValue {
			val = ctx.transferRetypeValue(instr, val, v.Type())
			if zerologapi.IsContextType(v.Type()) && val.fresh == 0 {
				val.fresh = domainOtherOnly
			}
		}
		ctx.transferSetResult(st, instr, val)
	case *ssa.TypeAssert:
		val := domainValue{fields: map[int]*domainValue{}}
		x := ctx.transferValue(st, instr.X)
		if instr.CommaOk {
			x = ctx.transferRetypeValue(instr, x,
				instr.Type().Underlying().(*types.Tuple).At(0).Type())
		} else {
			x = ctx.transferRetypeValue(instr, x, instr.Type())
		}
		val.fields[0] = &x
		ok := domainValue{}
		val.fields[1] = &ok
		ctx.transferSetResult(st, instr, val)
	case *ssa.Extract:
		tuple := ctx.transferValue(st, instr.Tuple)
		if f, ok := tuple.fields[instr.Index]; ok {
			ctx.transferSetResult(st, instr, f.clone())
		} else {
			ctx.transferSetResult(st, instr, ctx.transferUnknownOfValue(instr))
		}
	case *ssa.Field:
		x := ctx.transferValue(st, instr.X)
		if f, ok := x.fields[instr.Field]; ok {
			ctx.transferSetResult(st, instr, f.clone())
		} else {
			ctx.transferSetResult(st, instr, ctx.transferUnknownOfValue(instr))
		}
	case *ssa.FieldAddr:
		ctx.transferSetResult(st, instr, ctx.transferFieldAddr(st, ctx.transferValue(st, instr.X), instr.X.Type(), instr.Field, instr.Type()))
	case *ssa.IndexAddr:
		index := ctx.transferIndexPath(st, instr.Index)
		ctx.transferSetResult(st, instr, ctx.transferElemAddr(st, ctx.transferValue(st, instr.X), instr.X.Type(), index, instr.Type()))
	case *ssa.Index:
		x := ctx.transferValue(st, instr.X)
		if idx, ok := ctx.transferConstIndex(st, instr.Index); ok {
			if f, has := x.fields[idx]; has {
				ctx.transferSetResult(st, instr, f.clone())
				return
			}
		}
		val := domainBottomValue()
		for _, f := range x.fields {
			val.joinInto(*f)
		}
		if len(x.fields) == 0 {
			val = ctx.transferUnknownOfValue(instr)
		}
		ctx.transferSetResult(st, instr, val)
	case *ssa.Lookup:
		x := ctx.transferValue(st, instr.X)
		elem := instr.Type()
		if instr.CommaOk {
			elem = instr.Type().Underlying().(*types.Tuple).At(0).Type()
		}
		val := ctx.transferLoadElem(st, x, elem)
		if instr.CommaOk {
			tuple := domainValue{fields: map[int]*domainValue{0: &val, 1: {}}}
			ctx.transferSetResult(st, instr, tuple)
		} else {
			ctx.transferSetResult(st, instr, val)
		}
	case *ssa.Slice:
		ctx.transferSetResult(st, instr, ctx.transferSlice(st, instr))
	case *ssa.Range:
		ctx.transferSetResult(st, instr, ctx.transferValue(st, instr.X))
	case *ssa.Next:
		ctx.transferNext(st, instr)
	case *ssa.Select:
		ctx.transferSelect(st, instr)
	case *ssa.Send:
		ctx.transferStoreElem(st, ctx.transferValue(st, instr.Chan), ctx.transferValue(st, instr.X), instr.X.Type())
	case *ssa.Store:
		ctx.transferStore(st, ctx.transferValue(st, instr.Addr), instr.Addr, ctx.transferValue(st, instr.Val), instr.Val.Type())
	case *ssa.MapUpdate:
		ctx.transferStoreElem(st, ctx.transferValue(st, instr.Map), ctx.transferValue(st, instr.Value), instr.Value.Type())
	case *ssa.BinOp:
		ctx.transferSetResult(st, instr, ctx.transferBinOp(st, instr))
	case *ssa.UnOp:
		ctx.transferSetResult(st, instr, ctx.transferUnOp(st, instr))
	case *ssa.Call:
		ctx.transferSetResult(st, instr, ctx.transferCall(st, instr, &instr.Call, transferModeCall))
	case *ssa.Go:
		ctx.transferCall(st, instr, &instr.Call, transferModeGo)
	case *ssa.Defer:
		ctx.transferRegisterDeferred(st, instr, &instr.Call)
	case *ssa.RunDefers:
		ctx.transferApplyDeferred(st)
	case *ssa.DebugRef:
		// No effect.
	default:
		if v, isValue := instr.(ssa.Value); isValue {
			ctx.transferSetResult(st, instr, ctx.transferUnknownOfValue(v))
		}
	}
}

// transferNext transfers a range iteration step.
func (ctx *fixpointContext) transferNext(st *domainState, instr *ssa.Next) {
	e := ctx.e
	iter := ctx.transferValue(st, instr.Iter)
	var elem types.Type
	if rng, isRange := instr.Iter.(*ssa.Range); isRange {
		switch u := rng.X.Type().Underlying().(type) {
		case *types.Map:
			elem = u.Elem()
		case *types.Slice:
			elem = u.Elem()
		case *types.Pointer: // *[N]T
			if arr, isArray := u.Elem().Underlying().(*types.Array); isArray {
				elem = arr.Elem()
			}
		case *types.Array:
			elem = u.Elem()
		}
	}
	val := domainValue{fields: map[int]*domainValue{}}
	ok := domainValue{}
	val.fields[0] = &ok
	key := domainValue{}
	val.fields[1] = &key
	if elem != nil {
		elemVal := ctx.transferLoadElem(st, iter, elem)
		// A range over a slice or array also sees the elements of
		// the value itself.
		for _, f := range iter.fields {
			elemVal.joinInto(*f)
		}
		val.fields[2] = &elemVal
	} else {
		unknown := e.domainUnknownValue(nil)
		val.fields[2] = &unknown
	}
	ctx.transferSetResult(st, instr, val)
}

// transferSelect transfers a select: each receive loads its
// channel's element cell, each send stores to it.
func (ctx *fixpointContext) transferSelect(st *domainState, instr *ssa.Select) {
	val := domainValue{fields: map[int]*domainValue{}}
	index := domainValue{}
	val.fields[0] = &index
	field := 1
	for _, state := range instr.States {
		chanVal := ctx.transferValue(st, state.Chan)
		if state.Dir == types.SendOnly {
			ctx.transferStoreElem(st, chanVal, ctx.transferValue(st, state.Send), state.Send.Type())
		} else {
			elem := state.Chan.Type().Underlying().(*types.Chan).Elem()
			recv := ctx.transferLoadElem(st, chanVal, elem)
			val.fields[field] = &recv
			field++
		}
	}
	ctx.transferSetResult(st, instr, val)
}

// transferBinOp is the abstract value of a binary operation: a constant
// when both operands are, and otherwise nothing the domain keeps,
// except a pointer difference or unsafe arithmetic, which is
// unknown.
func (ctx *fixpointContext) transferBinOp(st *domainState, instr *ssa.BinOp) domainValue {
	x := ctx.transferValue(st, instr.X)
	y := ctx.transferValue(st, instr.Y)
	if x.constant.has && y.constant.has {
		switch instr.Op {
		case token.ADD, token.SUB, token.MUL, token.QUO, token.REM,
			token.AND, token.OR, token.XOR, token.SHL, token.SHR, token.AND_NOT:
			var n int64
			switch instr.Op {
			case token.ADD:
				n = x.constant.num + y.constant.num
			case token.SUB:
				n = x.constant.num - y.constant.num
			case token.MUL:
				n = x.constant.num * y.constant.num
			case token.QUO:
				if y.constant.num == 0 {
					return domainValue{}
				}
				n = x.constant.num / y.constant.num
			case token.REM:
				if y.constant.num == 0 {
					return domainValue{}
				}
				n = x.constant.num % y.constant.num
			case token.AND:
				n = x.constant.num & y.constant.num
			case token.OR:
				n = x.constant.num | y.constant.num
			case token.XOR:
				n = x.constant.num ^ y.constant.num
			case token.SHL:
				n = x.constant.num << y.constant.num
			case token.SHR:
				n = x.constant.num >> y.constant.num
			case token.AND_NOT:
				n = x.constant.num &^ y.constant.num
			}
			return domainValue{constant: domainConst{str: strconv.FormatInt(n, 10), num: n, has: true}}
		case token.EQL, token.NEQ, token.LSS, token.LEQ, token.GTR, token.GEQ:
			var holds bool
			switch instr.Op {
			case token.EQL:
				holds = x.constant.str == y.constant.str
			case token.NEQ:
				holds = x.constant.str != y.constant.str
			case token.LSS:
				holds = x.constant.num < y.constant.num
			case token.LEQ:
				holds = x.constant.num <= y.constant.num
			case token.GTR:
				holds = x.constant.num > y.constant.num
			case token.GEQ:
				holds = x.constant.num >= y.constant.num
			}
			return domainValue{constant: domainConst{str: strconv.FormatBool(holds), has: true}}
		}
	}
	if _, isPtr := instr.Type().Underlying().(*types.Pointer); isPtr {
		return ctx.transferUnknownOfValue(instr)
	}
	return domainValue{}
}

// transferUnOp is the abstract value of a unary operation: a load, a
// receive, or a constant operation.
func (ctx *fixpointContext) transferUnOp(st *domainState, instr *ssa.UnOp) domainValue {
	switch instr.Op {
	case token.MUL: // *x, a load
		return ctx.transferLoad(st, ctx.transferValue(st, instr.X), instr.Type())
	case token.ARROW: // <-ch
		return ctx.transferLoadElem(st, ctx.transferValue(st, instr.X), instr.Type())
	case token.NOT:
		if x := ctx.transferValue(st, instr.X); x.constant.has {
			return domainValue{constant: domainConst{str: strconv.FormatBool(x.constant.str != "true"), has: true}}
		}
	case token.SUB:
		if x := ctx.transferValue(st, instr.X); x.constant.has {
			return domainValue{constant: domainConst{str: strconv.FormatInt(-x.constant.num, 10), num: -x.constant.num, has: true}}
		}
	case token.XOR:
		if x := ctx.transferValue(st, instr.X); x.constant.has {
			return domainValue{constant: domainConst{str: strconv.FormatInt(^x.constant.num, 10), num: ^x.constant.num, has: true}}
		}
	}
	if _, isPtr := instr.Type().Underlying().(*types.Pointer); isPtr {
		return ctx.transferUnknownOfValue(instr)
	}
	return domainValue{}
}

// transferConstIndex is the constant index of an index value, if it has one.
func (ctx *fixpointContext) transferConstIndex(st *domainState, index ssa.Value) (int, bool) {
	val := ctx.transferValue(st, index)
	if val.constant.has && val.constant.num >= 0 && val.constant.num < 1<<20 {
		return int(val.constant.num), true
	}
	return 0, false
}

// transferSlice is the value of a sub-slice: a view of the base
// object at the low bound's offset, so an element store through
// the view and a load through the base meet in the base cell.
func (ctx *fixpointContext) transferSlice(st *domainState, instr *ssa.Slice) domainValue {
	e := ctx.e
	x := ctx.transferValue(st, instr.X)
	offset := 0
	known := true
	if instr.Low != nil {
		offset, known = ctx.transferConstIndex(st, instr.Low)
	}
	if known && offset == 0 {
		return x
	}
	val := domainBottomValue()
	for _, t := range x.points.tokens {
		if t < 0 {
			val.joinInto(domainTokenValue(t))
			continue
		}
		base := e.transferCellOfAddr(int(t))
		path := "@"
		if known {
			start := 0
			if len(base.path) > 1 && base.path[0] == '@' {
				start, _ = strconv.Atoi(base.path[1:])
			}
			path = "@" + strconv.Itoa(start+offset)
		}
		val.joinInto(domainObjectValue(e.addrObj(base.obj, path, instr.Type())))
	}
	if len(x.points.tokens) == 0 {
		return e.domainUnknownValue(instr.Type())
	}
	return val
}

// transferIndexPath is the cell path selection of an index: its constant
// value, or the summary "*".
func (ctx *fixpointContext) transferIndexPath(st *domainState, index ssa.Value) string {
	if idx, ok := ctx.transferConstIndex(st, index); ok {
		return strconv.Itoa(idx)
	}
	return "*"
}

// transferInitCell initializes a cell of a newly made domainObject to the zero
// value of its type. Where an earlier instance is kept live, the
// zero joins what the cell held; otherwise it replaces it.
func (ctx *fixpointContext) transferInitCell(st *domainState, cell domainCell, typ types.Type, site int) {
	e := ctx.e
	e.cellTypes[cell] = typ
	zero := e.domainZeroValue(typ, site)
	if e.objects[cell.obj].loop && ctx.transferOtherLiveReference(st, cell.obj, nil) {
		ctx.transferStoreCell(st, cell, zero, typ, false, false)
		return
	}
	ctx.transferStoreCell(st, cell, zero, typ, true, false)
}

// transferCellOfAddr is the cell an address domainObject points to.
func (e *fixpointEngine) transferCellOfAddr(obj int) domainCell {
	o := e.objects[obj]
	if o.kind == domainObjectAddr {
		return domainCell{obj: o.addrBase, path: o.addrPath}
	}
	return domainCell{obj: obj}
}

// load reads the value at the addresses addr may hold.
func (ctx *fixpointContext) transferLoad(st *domainState, addr domainValue, typ types.Type) domainValue {
	e := ctx.e
	val := domainBottomValue()
	seen := false
	for _, t := range addr.points.tokens {
		seen = true
		switch t {
		case domainTokenNil:
			// A load of nil panics; it gives nothing.
		case domainTokenUnknown:
			val.joinInto(e.domainUnknownValue(typ))
		default:
			val.joinInto(ctx.transferLoadCell(st, e.transferCellOfAddr(int(t)), typ))
		}
	}
	if !seen {
		return e.domainUnknownValue(typ)
	}
	return val
}

// transferLoadElem reads the element cell of a slice, map or channel value.
func (ctx *fixpointContext) transferLoadElem(st *domainState, x domainValue, typ types.Type) domainValue {
	e := ctx.e
	val := domainBottomValue()
	seen := false
	for _, t := range x.points.tokens {
		seen = true
		switch t {
		case domainTokenNil:
			val.joinInto(e.domainZeroValue(typ, -1))
		case domainTokenUnknown:
			val.joinInto(e.domainUnknownValue(typ))
		default:
			val.joinInto(ctx.transferLoadCell(st, domainCell{obj: e.transferCellOfAddr(int(t)).obj, path: "*"}, typ))
		}
	}
	if !seen {
		return e.domainUnknownValue(typ)
	}
	return val
}

// transferLoadCell reads a cell: its own value, joined with the
// weak writes of its may-alias writers. A cell no store has
// reached holds the zero value for an object the analysis made,
// and an unknown value of that cell's origin for an unknown
// object, a global, or a cell of one; the unknown value is
// materialized, so a later store and a later load meet in it.
func (ctx *fixpointContext) transferLoadCell(st *domainState, cell domainCell, typ types.Type) domainValue {
	e := ctx.e
	if !e.domainKeepType(typ) {
		return domainValue{}
	}
	if domainIsComposite(typ) {
		// Assemble the fields from their cells when any is there.
		fields := domainFieldTypes(typ)
		val := domainValue{fields: make(map[int]*domainValue)}
		any := false
		for i, ft := range fields {
			if !e.domainKeepType(ft) {
				continue
			}
			sub := domainCell{obj: cell.obj, path: domainFieldPath(cell.path, strconv.Itoa(i))}
			if _, ok := st.cells[sub]; ok {
				any = true
			}
			f := ctx.transferLoadCell(st, sub, ft)
			val.fields[i] = &f
		}
		if any {
			return val
		}
		if cur, ok := st.cells[cell]; ok && len(cur.fields) > 0 {
			return cur.clone()
		}
		return val
	}
	var val domainValue
	if cur, ok := st.cells[cell]; ok {
		val = cur
		// A constant-index element also holds what a store at a
		// computed index put in the summary cell.
		if sibling, ok := transferSummarySibling(cell); ok {
			if summary, ok := st.cells[sibling]; ok {
				joined := val
				joined.joinInto(summary)
				val = joined
			}
		}
	} else if obj := e.objects[cell.obj]; obj.unknown || obj.global {
		// Materialize the cell: what it holds is kept, and a
		// later weak store or strong update must see it. The
		// value is the unknown object of this cell as origin,
		// summarizing the instances the cell may hold over the
		// run, so two loads of it are the same object and a
		// store through one weak-writes the other.
		val = e.domainMaterializedValue(typ, cell)
		st.cells[cell] = val
		e.registerCell(cell)
	} else if sibling, ok := transferSummarySibling(cell); ok && st.cells[sibling].points.tokens != nil {
		val = st.cells[sibling]
		joined := val
		joined.joinInto(e.domainZeroValue(typ, -1))
		val = joined
	} else {
		site := cell.obj
		if cell.path != "" {
			site = e.addrObj(cell.obj, cell.path, typ)
		}
		val = e.domainZeroValue(typ, site)
	}
	// A summary element cell also holds what stores at constant
	// indexes put in their cells: a copy or a range reads the
	// summary cell.
	if prefix, ok := transferSummaryPrefix(cell.path); ok {
		for _, sibling := range e.cellsByObj[cell.obj] {
			written, present := st.cells[sibling]
			if !present || !transferConstantIndexPath(sibling.path, prefix) {
				continue
			}
			joined := val
			joined.joinInto(written)
			val = joined
		}
		for weakKey, writers := range st.weakCells {
			if weakKey.typeKey != e.objects[cell.obj].typeKey ||
				!transferConstantIndexPath(weakKey.path, prefix) {
				continue
			}
			for writer, written := range writers {
				if writer == cell.obj {
					continue
				}
				if !e.objects[writer].domainMayAliasClass() &&
					!e.objects[cell.obj].domainMayAliasClass() {
					continue
				}
				joined := val
				joined.joinInto(written)
				val = joined
			}
		}
	}
	if domainBasicType(typ) {
		// A basic cell is kept as a constant in its own cell
		// only, with no weak write to join.
		return val
	}
	// The weak writes of the may-alias writers: every writer but
	// this cell's object, a known-site writer counting only when
	// this object is of unknown class.
	key := domainWeakKey{typeKey: e.objects[cell.obj].typeKey, path: cell.path}
	for writer, written := range st.weakCells[key] {
		if writer == cell.obj {
			continue
		}
		if !e.objects[writer].domainMayAliasClass() &&
			!e.objects[cell.obj].domainMayAliasClass() {
			continue
		}
		joined := val
		joined.joinInto(written)
		val = joined
	}
	return val
}

// transferStore writes val to the addresses addr may hold. The store
// is strong on its own cell only where the address holds that one
// cell alone and the cell is exact (transferExactCell, and the
// step-4 decisions of docs/REDESIGN.md); it weak-writes the
// may-alias cells either way, and joins its own cell where it is
// not strong.
func (ctx *fixpointContext) transferStore(st *domainState, addr domainValue, addrVal ssa.Value, val domainValue, typ types.Type) {
	e := ctx.e
	var targets []domainCell
	seen := make(map[domainCell]bool)
	for _, t := range addr.points.tokens {
		var cell domainCell
		switch t {
		case domainTokenNil:
			continue
		case domainTokenUnknown:
			cell = domainCell{obj: e.originObj("", transferAddrType(addrVal), false, nil, 0)}
		default:
			cell = e.transferCellOfAddr(int(t))
		}
		if !seen[cell] {
			seen[cell] = true
			targets = append(targets, cell)
		}
	}
	strong := len(addr.points.tokens) == 1 && len(targets) == 1 &&
		ctx.transferExactCell(st, targets[0], addrVal)
	for _, cell := range targets {
		ctx.transferStoreCell(st, cell, val, typ, strong, true)
	}
	// A value stored where another function or goroutine may read
	// it escapes: a func literal there is seeded unknown. What is
	// stored in a global, or through an address the analysis
	// cannot name at all, is havoced as an unseen call would: the
	// address of a local stored there may be written through by
	// anyone who reads it. A store through a parameter is not
	// havoced: the weak writes are what another reference sees,
	// and a read back through the same parameter is the common
	// case the per-origin objects are for.
	escapes := len(targets) == 0 || !strong
	havoc := len(targets) == 0
	for _, cell := range targets {
		if e.objects[cell.obj].global {
			escapes, havoc = true, true
		}
		if e.objects[cell.obj].domainMayAliasClass() {
			// A func literal stored where the caller may read
			// it escapes however exact the cell is, and the
			// address of a local stored there may be written
			// through by anyone who reads it.
			escapes = true
			for _, t := range val.points.tokens {
				if t >= 0 && e.objects[t].siteFn == ctx.fn &&
					(e.objects[t].kind == domainObjectAddr ||
						e.objects[t].kind == domainObjectCell) {
					havoc = true
				}
			}
		}
	}
	if escapes {
		ctx.transferEscapeFuncs(st, val)
	}
	if havoc {
		ctx.transferHavoc(st, transferCallPlan{args: []domainValue{val}})
	}
}

// transferAddrType is the type of an address value, for its unknown object.
func transferAddrType(v ssa.Value) types.Type {
	if v == nil {
		return types.Typ[types.UnsafePointer]
	}
	return v.Type()
}

// transferExactCell reports whether a store to cell may replace it:
// the path is exact, no goroutine or escaping closure may write it
// concurrently, and the object is one instance for the whole run
// or no other live reference may hold another instance of it. A
// global is never replaced. The excluded values are the reference
// the write goes through, and values derived from it the same way.
func (ctx *fixpointContext) transferExactCell(st *domainState, cell domainCell, exclude ...ssa.Value) bool {
	return ctx.transferExactObject(st, cell.obj, exclude...) && !cell.isSummary()
}

// transferExactObject reports whether obj is one instance a write
// through the excluded values may replace the state of, as
// transferExactCell says of a cell.
func (ctx *fixpointContext) transferExactObject(st *domainState, obj int, exclude ...ssa.Value) bool {
	return ctx.transferExactObjectReachable(st, obj, nil, exclude...)
}

// transferExactObjectReachable is transferExactObject with the
// other-live-reference reachable set computed once by the caller,
// for a summary application asking about many objects at once.
//
//declscope:shared // summary.go use it across the abstract interpretation
func (ctx *fixpointContext) transferExactObjectReachable(st *domainState, obj int, reachable map[int]bool, exclude ...ssa.Value) bool {
	e := ctx.e
	object := e.objects[obj]
	if object.global || st.concurrent[obj] {
		return false
	}
	if object.single {
		return true
	}
	if !object.unknown && !object.loop && object.siteFn == ctx.fn {
		return true
	}
	if reachable != nil {
		return !reachable[obj]
	}
	return !ctx.transferOtherLiveReference(st, obj, exclude...)
}

// transferStoreElem writes val to the element cell of a slice, map or
// channel value, weakly: a summary cell stands for many elements.
func (ctx *fixpointContext) transferStoreElem(st *domainState, x, val domainValue, typ types.Type) {
	for _, t := range x.points.tokens {
		if t >= 0 {
			ctx.transferStoreCell(st, domainCell{obj: ctx.e.transferCellOfAddr(int(t)).obj, path: "*"}, val, typ, false, true)
		}
	}
	ctx.transferEscapeFuncs(st, val)
}

// transferStoreCell writes val to cell, replacing it when strong and
// joining otherwise, and weak-writing the may-alias cells when
// weak holds: initializing a cell and storing a closure binding
// are not writes another reference sees, and do not weak-write. A
// composite value is distributed to the cells of its fields.
func (ctx *fixpointContext) transferStoreCell(st *domainState, cell domainCell, val domainValue, typ types.Type, strong, weak bool) {
	e := ctx.e
	if !e.domainKeepType(typ) {
		return
	}
	e.cellTypes[cell] = typ
	e.registerCell(cell)
	ctx.writes.cells[cell] = true
	if e.writtenCells[ctx.fn] == nil {
		e.writtenCells[ctx.fn] = make(map[domainCell]bool)
	}
	e.writtenCells[ctx.fn][cell] = true
	if transferIsSummaryPath(cell.path) {
		// A store at a computed index may write any element:
		// it joins the constant-index cells already there.
		for _, sibling := range e.cellsByObj[cell.obj] {
			if _, present := st.cells[sibling]; present && sibling != cell &&
				transferIsConstSibling(cell, sibling) {
				ctx.transferStoreCell(st, sibling, val, typ, false, weak)
			}
		}
	}
	if domainIsComposite(typ) {
		for i, ft := range domainFieldTypes(typ) {
			if !e.domainKeepType(ft) {
				continue
			}
			sub := domainCell{obj: cell.obj, path: domainFieldPath(cell.path, strconv.Itoa(i))}
			f := e.domainZeroValue(ft, -1)
			if field, ok := val.fields[i]; ok {
				f = *field
			}
			ctx.transferStoreCell(st, sub, f, ft, strong, weak)
		}
		return
	}
	if weak && e.domainRelevantType(typ) {
		key := domainWeakKey{typeKey: e.objects[cell.obj].typeKey, path: cell.path}
		st.domainWeakCellWrite(key, cell.obj, val)
		ctx.writes.recordWeakCell(key, cell.obj)
	}
	if strong {
		st.cells[cell] = val
		return
	}
	if cur, ok := st.cells[cell]; ok {
		joined := cur
		joined.joinInto(val)
		st.cells[cell] = joined
		return
	}
	// A weak store joins what the cell held before any store the
	// analysis saw: the zero value of a made object, an unknown
	// value of an unknown object or a global. The load also joins
	// the weak writes of the aliases, this store's included by
	// writer; its own writer is skipped there, and val joins here.
	joined := ctx.transferLoadCell(st, cell, typ)
	joined.joinInto(val)
	st.cells[cell] = joined
}

// transferIsSummaryPath reports whether the last selection of path is the
// functionSummary "*".
func transferIsSummaryPath(path string) bool {
	return path == "*" || len(path) > 2 && path[len(path)-2:] == ".*"
}

// transferSummaryPrefix is the path prefix before a summary
// element selection, when path ends in one.
func transferSummaryPrefix(path string) (string, bool) {
	if path == "*" {
		return "", true
	}
	if len(path) > 2 && path[len(path)-2:] == ".*" {
		return path[:len(path)-1], true
	}
	return "", false
}

// transferConstantIndexPath reports whether path is prefix
// followed by one constant index.
func transferConstantIndexPath(path string, prefix string) bool {
	if len(path) <= len(prefix) || path[:len(prefix)] != prefix {
		return false
	}
	for _, r := range path[len(prefix):] {
		if r < '0' || r > '9' {
			return false
		}
	}
	return true
}

// transferSummarySibling is the summary cell beside a constant-index cell.
func transferSummarySibling(cell domainCell) (domainCell, bool) {
	path := cell.path
	last := path
	prefix := ""
	for i := len(path) - 1; i >= 0; i-- {
		if path[i] == '.' {
			prefix, last = path[:i+1], path[i+1:]
			break
		}
	}
	if last == "" || last == "*" {
		return domainCell{}, false
	}
	for _, r := range last {
		if r < '0' || r > '9' {
			return domainCell{}, false
		}
	}
	return domainCell{obj: cell.obj, path: prefix + "*"}, true
}

// transferIsConstSibling reports whether sibling is a constant-index cell
// beside the summary cell cell.
func transferIsConstSibling(cell, sibling domainCell) bool {
	functionSummary, ok := transferSummarySibling(sibling)
	return ok && functionSummary == cell
}

// transferFieldAddr is the address of a field of the structs x may point to.
func (ctx *fixpointContext) transferFieldAddr(st *domainState, x domainValue, xType types.Type, field int, resultType types.Type) domainValue {
	e := ctx.e
	val := domainBottomValue()
	for _, t := range x.points.tokens {
		switch t {
		case domainTokenNil:
			val.joinInto(domainTokenValue(domainTokenNil))
		case domainTokenUnknown:
			base := e.originObj("", xType, false, nil, 0)
			val.joinInto(domainObjectValue(e.addrObj(base, strconv.Itoa(field), resultType)))
		default:
			base := e.transferCellOfAddr(int(t))
			path := domainFieldPath(base.path, strconv.Itoa(field))
			val.joinInto(domainObjectValue(e.addrObj(base.obj, path, resultType)))
		}
	}
	if len(x.points.tokens) == 0 {
		return e.domainUnknownValue(resultType)
	}
	return val
}

// transferElemAddr is the address of an element of the slices or arrays x
// may hold, at the index path sel.
func (ctx *fixpointContext) transferElemAddr(st *domainState, x domainValue, xType types.Type, sel string, resultType types.Type) domainValue {
	e := ctx.e
	val := domainBottomValue()
	for _, t := range x.points.tokens {
		switch t {
		case domainTokenNil:
			val.joinInto(domainTokenValue(domainTokenNil))
		case domainTokenUnknown:
			base := e.originObj("", xType, false, nil, 0)
			val.joinInto(domainObjectValue(e.addrObj(base, sel, resultType)))
		default:
			base := e.transferCellOfAddr(int(t))
			if len(base.path) > 0 && base.path[0] == '@' {
				// An element of a sub-slice view is at the
				// view's offset plus the index in the base.
				path := "*"
				if len(base.path) > 1 && sel != "*" {
					offset, _ := strconv.Atoi(base.path[1:])
					index, _ := strconv.Atoi(sel)
					path = strconv.Itoa(offset + index)
				}
				val.joinInto(domainObjectValue(e.addrObj(base.obj, path, resultType)))
				continue
			}
			path := domainFieldPath(base.path, sel)
			// An element of a slice object is at its functionSummary or
			// constant-index cell, not under its deref cell.
			if base.path == "" && e.objects[t].kind == domainObjectCell {
				path = sel
			}
			val.joinInto(domainObjectValue(e.addrObj(base.obj, path, resultType)))
		}
	}
	if len(x.points.tokens) == 0 {
		return e.domainUnknownValue(resultType)
	}
	return val
}

// transferReachableObjects is the set of objects reachable from roots in
// st, through the cells of reachable objects. The cells of global
// objects in st are roots too, and those of unknown objects when
// unknownRoots holds: what they hold is kept whether or not a live
// value names them. A caller that asks what a call can reach
// passes false: an unknown cell the arguments do not reach is one
// the callee cannot name, and the weak writes cover its aliases.
//
//declscope:shared // summary.go use it across the abstract interpretation
func (e *fixpointEngine) transferReachableObjects(st *domainState, roots []domainValue, unknownRoots bool, excludedCells map[domainCell]bool, maxDepth int) map[int]bool {
	seen := make(map[int]bool)
	depth := make(map[int]int)
	var queue []int
	var add func(val domainValue, d int)
	add = func(val domainValue, d int) {
		for _, t := range val.points.tokens {
			if obj, isObj := t.object(); isObj && !seen[obj] {
				seen[obj] = true
				depth[obj] = d
				queue = append(queue, obj)
			}
		}
		for _, f := range val.fields {
			add(*f, d)
		}
	}
	for _, root := range roots {
		add(root, 0)
	}
	// Global cells are roots, and unknown cells when asked: what
	// they hold is kept whether or not a live value names them.
	rootObjs := e.globalObjs
	if unknownRoots {
		for cell := range st.cells {
			if e.objects[cell.obj].unknown && !excludedCells[cell] {
				if !seen[cell.obj] {
					seen[cell.obj] = true
					queue = append(queue, cell.obj)
				}
				add(st.cells[cell], 1)
			}
		}
	}
	for _, obj := range rootObjs {
		for _, cell := range e.cellsByObj[obj] {
			if excludedCells[cell] {
				continue
			}
			if val, ok := st.cells[cell]; ok {
				if !seen[obj] {
					seen[obj] = true
					queue = append(queue, obj)
				}
				add(val, 1)
			}
		}
	}
	for len(queue) > 0 {
		obj := queue[len(queue)-1]
		queue = queue[:len(queue)-1]
		if e.objects[obj].kind == domainObjectAddr {
			base := e.objects[obj].addrBase
			if !seen[base] {
				seen[base] = true
				depth[base] = depth[obj]
				queue = append(queue, base)
			}
		}
		if maxDepth > 0 && depth[obj] >= maxDepth {
			continue
		}
		for _, cell := range e.cellsByObj[obj] {
			if val, ok := st.cells[cell]; ok {
				add(val, depth[obj]+1)
			}
		}
	}
	return seen
}

// transferIdentityAncestors is the values v is derived from without
// changing which instance it is: the holder a field address was
// selected from, the address a load read, the value a conversion
// or a sub-slice was taken of. A Phi is not walked: it may hold
// either edge's instance. A reference through an ancestor, or
// through a value derived from v the same way, is the same
// instance as v; a sibling load from the same holder is not.
func (e *fixpointEngine) transferIdentityAncestors(v ssa.Value) map[ssa.Value]bool {
	if e.identityAncestors == nil {
		e.identityAncestors = make(map[ssa.Value]map[ssa.Value]bool)
	}
	if ancestors, ok := e.identityAncestors[v]; ok {
		return ancestors
	}
	ancestors := make(map[ssa.Value]bool)
	e.identityAncestors[v] = ancestors
	var base ssa.Value
	switch v := v.(type) {
	case *ssa.FieldAddr:
		base = v.X
	case *ssa.IndexAddr:
		base = v.X
	case *ssa.Field:
		base = v.X
	case *ssa.UnOp:
		if v.Op == token.MUL {
			base = v.X
		}
	case *ssa.MakeInterface:
		base = v.X
	case *ssa.ChangeInterface:
		base = v.X
	case *ssa.ChangeType:
		base = v.X
	case *ssa.Convert:
		base = v.X
	case *ssa.Slice:
		base = v.X
	case *ssa.Extract:
		base = v.Tuple
	}
	if base != nil {
		ancestors[base] = true
		for ancestor := range e.transferIdentityAncestors(base) {
			ancestors[ancestor] = true
		}
	}
	return ancestors
}

// transferOtherLiveReference reports whether obj is reachable in st from a
// live value other than the excluded values and the values derived
// from them, a deferred call, or a global or unknown cell: an
// instance of it may be kept from an earlier iteration or call,
// and a strong update would erase it.
func (ctx *fixpointContext) transferOtherLiveReference(st *domainState, obj int, exclude ...ssa.Value) bool {
	return ctx.transferOtherLiveReachable(st, exclude...)[obj]
}

// transferOtherLiveReachable is the set of objects reachable from
// a live value other than the excluded values, as
// transferOtherLiveReference says.
//
//declscope:shared // summary.go use it across the abstract interpretation
func (ctx *fixpointContext) transferOtherLiveReachable(st *domainState, exclude ...ssa.Value) map[int]bool {
	excluded := make(map[ssa.Value]bool)
	for _, v := range exclude {
		if v != nil {
			excluded[v] = true
		}
	}
	var roots []domainValue
	for v, val := range st.vals {
		if excluded[v] {
			continue
		}
		same := false
		for _, other := range exclude {
			if other == nil {
				continue
			}
			if ctx.e.transferIdentityAncestors(v)[other] ||
				ctx.e.transferIdentityAncestors(other)[v] {
				same = true
				break
			}
		}
		if !same {
			roots = append(roots, val)
		}
	}
	for _, d := range st.deferred {
		for _, plan := range d.plans {
			roots = append(roots, plan.recv)
			roots = append(roots, plan.args...)
			roots = append(roots, plan.bindings...)
		}
	}
	// The cell an excluded value was loaded from holds the object
	// by construction; it is not another reference to it, unless
	// it is a global cell, which other code may change between
	// the two reads.
	excludedCells := make(map[domainCell]bool)
	for _, v := range exclude {
		if v == nil {
			continue
		}
		chain := []ssa.Value{v}
		for ancestor := range ctx.e.transferIdentityAncestors(v) {
			chain = append(chain, ancestor)
		}
		for _, ancestor := range chain {
			load, isLoad := ancestor.(*ssa.UnOp)
			if !isLoad || load.Op != token.MUL {
				continue
			}
			for _, t := range ctx.transferValueOf(st, load.X).points.tokens {
				if t >= 0 {
					cell := ctx.e.transferCellOfAddr(int(t))
					if !ctx.e.objects[cell.obj].global {
						excludedCells[cell] = true
					}
				}
			}
		}
	}
	return ctx.e.transferReachableObjects(st, roots, true, excludedCells, 0)
}

// transferEscapeFuncs seeds every func literal in val with an unknown
// entry, in the state st, and joins its writes into st as
// interference: it may run at any later point.
func (ctx *fixpointContext) transferEscapeFuncs(st *domainState, val domainValue) {
	e := ctx.e
	for _, t := range val.points.tokens {
		if t < 0 || e.objects[t].kind != domainObjectFunc {
			continue
		}
		fn := e.objects[t].fn
		if fn == nil {
			continue
		}
		e.markEscaped(int(t))
		e.recordCallEdge(ctx.fn, fn)
		bindings := ctx.transferBindingsOf(st, int(t))
		// The objects it captured may be written concurrently.
		for obj := range e.transferReachableObjects(st, bindings, false, nil, 0) {
			st.concurrent[obj] = true
		}
		args := make([]domainValue, len(fn.Params))
		for i, param := range fn.Params {
			args[i] = e.domainUnknownOriginValue(param.Type(), fmt.Sprintf("param:%p", param), true, fn)
		}
		if e.summaryJoinEntry(fn, st, args, bindings) {
			e.dirty = true
		}
		ctx.transferApplyInterference(st, fn)
	}
	for _, f := range val.fields {
		ctx.transferEscapeFuncs(st, *f)
	}
}

// transferBindingsOf is the closure bindings held in the cells of a func
// domainObject.
func (ctx *fixpointContext) transferBindingsOf(st *domainState, obj int) []domainValue {
	fn := ctx.e.objects[obj].fn
	if fn == nil {
		return nil
	}
	bindings := make([]domainValue, len(fn.FreeVars))
	for i, free := range fn.FreeVars {
		cell := domainCell{obj: obj, path: "bind" + strconv.Itoa(i)}
		bindings[i] = ctx.transferLoadCell(st, cell, free.Type())
	}
	return bindings
}

// transferApplyInterference joins the writes of fn's functionSummary into st, as a
// call that may run at any point does: even a must-write only
// joins, since st may be read before it runs.
func (ctx *fixpointContext) transferApplyInterference(st *domainState, fn *ssa.Function) {
	if ctx.appliedSummaries != nil {
		ctx.appliedSummaries[fn] = true
	}
	e := ctx.e
	sum := e.summaries[fn]
	if sum == nil || sum.exit == nil || sum.exit.bottom {
		return
	}
	for cell := range sum.mayCells {
		if val, ok := sum.exit.cells[cell]; ok {
			e.summaryJoinCell(st, cell, val)
			ctx.writes.cells[cell] = true
			if e.writtenCells[ctx.fn] == nil {
				e.writtenCells[ctx.fn] = make(map[domainCell]bool)
			}
			e.writtenCells[ctx.fn][cell] = true
		}
	}
	for obj := range sum.mayProv {
		st.prov[obj] = e.domainOwnProvOf(st, obj) | e.domainOwnProvOf(sum.exit, obj)
		ctx.writes.prov[obj] = true
	}
	// The weak writes of the summary join by writer, as a write
	// of the caller would: an alias of what it wrote reads them.
	for key, writers := range sum.exit.weakCells {
		for writer, val := range writers {
			st.domainWeakCellWrite(key, writer, val)
			ctx.writes.recordWeakCell(key, writer)
		}
	}
	for typeKey, writers := range sum.exit.weakProv {
		for writer, prov := range writers {
			st.domainWeakProvWrite(typeKey, writer, prov)
			ctx.writes.recordWeakProv(typeKey, writer)
		}
	}
	for obj := range sum.exit.concurrent {
		st.concurrent[obj] = true
	}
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
//declscope:shared // summary.go use it across the abstract interpretation
type transferCallPlan struct {
	//
	//declscope:private
	kind transferCallKind
	//
	//declscope:private
	fn *ssa.Function // transferCallKnown
	//
	//declscope:private
	bindings []domainValue
	//
	//declscope:private
	api zerologapi.Method // transferCallZerolog
	//
	//declscope:private
	tf *types.Func
	//
	//declscope:private
	recv domainValue
	//
	//declscope:private
	recvVal ssa.Value
	//
	//declscope:private
	recvAddr domainValue
	//
	//declscope:private
	recvType types.Type
	//
	//declscope:private
	hasRecv bool
	//
	//declscope:private
	args []domainValue
	//
	//declscope:private
	builtin string
	//
	//declscope:private
	result types.Type
}

//declscope:shared // domain.go, fixpoint.go, summary.go use it across the abstract interpretation
func (p transferCallPlan) clone() transferCallPlan {
	out := p
	out.bindings = summaryCloneValues(p.bindings)
	out.args = summaryCloneValues(p.args)
	out.recv = p.recv.clone()
	out.recvAddr = p.recvAddr.clone()
	return out
}

// joinInto joins o's snapshot values into p, for two registrations
// of one defer statement.
//
//declscope:shared // domain.go, fixpoint.go, summary.go use it across the abstract interpretation
func (p *transferCallPlan) joinInto(o transferCallPlan) bool {
	changed := false
	joinValues := func(dst, src []domainValue) {
		for i := range dst {
			if i < len(src) {
				joined := dst[i].clone()
				joined.joinInto(src[i])
				if !joined.equal(dst[i]) {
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
			p.recv, p.hasRecv = o.recv.clone(), true
			p.recvAddr, p.recvType = o.recvAddr.clone(), o.recvType
			changed = true
		} else {
			joined := p.recv.clone()
			joined.joinInto(o.recv)
			if !joined.equal(p.recv) {
				p.recv = joined
				changed = true
			}
			joined = p.recvAddr.clone()
			joined.joinInto(o.recvAddr)
			if !joined.equal(p.recvAddr) {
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
func (ctx *fixpointContext) transferRecvAddrOf(st *domainState, plan *transferCallPlan) {
	load, isLoad := plan.recvVal.(*ssa.UnOp)
	if !isLoad || load.Op != token.MUL {
		return
	}
	plan.recvAddr = ctx.transferValueOf(st, load.X)
	plan.recvType = load.Type()
}

// transferResolveCall resolves a call to one or more plans: a call through
// a value that may hold several func literals is one plan each.
func (ctx *fixpointContext) transferResolveCall(st *domainState, cc *ssa.CallCommon) []transferCallPlan {
	e := ctx.e
	args := make([]domainValue, len(cc.Args))
	for i, arg := range cc.Args {
		args[i] = ctx.transferValue(st, arg)
	}
	result := transferCallResultType(cc)
	if cc.IsInvoke() {
		recv := ctx.transferValue(st, cc.Value)
		// An invoke on a value that may hold an event is checked
		// as the terminator it names; on a Logger, as direct
		// logging. Anything else is unseen.
		for _, t := range recv.points.tokens {
			if t < 0 {
				continue
			}
			obj := e.objects[t]
			if (obj.kind == domainObjectEvent || zerologapi.TypeOf(obj.typ) == zerologapi.TypeEvent) &&
				cc.Method.Signature().Results().Len() == 0 {
				return []transferCallPlan{{
					kind: transferCallZerolog, tf: cc.Method, recv: recv, recvVal: cc.Value,
					hasRecv: true, args: args, result: result,
					api: zerologapi.Method{Kind: zerologapi.KindTerminator, Recv: zerologapi.TypeEvent},
				}}
			}
			if (obj.kind == domainObjectLogger || zerologapi.TypeOf(obj.typ) == zerologapi.TypeLogger) &&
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
		if tf, isFunc := fn.Object().(*types.Func); isFunc {
			if plan, ok := ctx.transferDeclaredPlan(st, cc, fn, tf, args, result); ok {
				return []transferCallPlan{plan}
			}
		}
		// A func literal called where it is made, or a wrapper
		// (a bound method, a method expression, a promoted
		// method) called directly.
		var bindings []domainValue
		if mc, isClosure := cc.Value.(*ssa.MakeClosure); isClosure {
			// The bindings are what the closure object holds:
			// the values at its creation, which may no longer be
			// live at the call.
			bindings = ctx.transferBindingsOf(st, e.closureObj(mc, fn, false))
		}
		if plan, ok := ctx.transferWrapperPlan(st, cc, fn, bindings, args, result); ok {
			return []transferCallPlan{plan}
		}
		e.ensureFunc(fn)
		return []transferCallPlan{{kind: transferCallKnown, fn: fn, bindings: bindings, args: args, result: result}}
	}
	// A call through a value.
	callee := ctx.transferValue(st, cc.Value)
	var plans []transferCallPlan
	unseen := len(callee.points.tokens) == 0
	for _, t := range callee.points.tokens {
		switch {
		case t == domainTokenNil:
		case t == domainTokenUnknown:
			unseen = true
		case e.objects[t].kind == domainObjectFunc:
			fn := e.objects[t].fn
			bindings := ctx.transferBindingsOf(st, int(t))
			if plan, ok := ctx.transferWrapperPlan(st, cc, fn, bindings, args, result); ok {
				plans = append(plans, plan)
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

// transferDeclaredPlan resolves a call of a declared function or method.
// ok is false when it is a function of the package, to be taken by
// functionSummary, or a wrapper of one.
func (ctx *fixpointContext) transferDeclaredPlan(st *domainState, cc *ssa.CallCommon, fn *ssa.Function, tf *types.Func, args []domainValue, result types.Type) (transferCallPlan, bool) {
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
func (ctx *fixpointContext) transferWrapperPlan(st *domainState, cc *ssa.CallCommon, fn *ssa.Function, bindings, args []domainValue, result types.Type) (transferCallPlan, bool) {
	if fn == nil || fn.Synthetic == "" {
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
func (ctx *fixpointContext) transferResolveEmbedded(st *domainState, recvVal ssa.Value, recv domainValue, tf *types.Func, api zerologapi.Method) domainValue {
	if zerologapi.TypeOf(recvVal.Type()) == api.Recv {
		// A Logger or Context method may run on a pointer to the
		// value, as lc.Info() does for a local lc: the receiver
		// is what the pointer holds.
		if api.Recv != zerologapi.TypeEvent {
			if ptr, isPtr := types.Unalias(recvVal.Type()).Underlying().(*types.Pointer); isPtr {
				return ctx.transferLoad(st, recv, ptr.Elem())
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
			addr := ctx.transferFieldAddr(st, cur, curType, field, types.NewPointer(domainFieldTypes(structType)[field]))
			curType = domainFieldTypes(structType)[field]
			cur = ctx.transferLoad(st, addr, curType)
		} else {
			if f, ok := cur.fields[field]; ok {
				cur = f.clone()
			} else {
				cur = ctx.e.domainUnknownValue(domainFieldTypes(curType)[field])
			}
			curType = domainFieldTypes(curType)[field]
		}
	}
	return cur
}

// transferResolveEmbeddedValue is transferResolveEmbedded for a receiver held as a
// value, as a bound method's binding is: the embedded field is read
// from the struct value or through the pointer it holds.
func (ctx *fixpointContext) transferResolveEmbeddedValue(st *domainState, recv domainValue, tf *types.Func, api zerologapi.Method) domainValue {
	// The binding's type is the receiver type of the wrapper,
	// which the value alone does not carry; a struct value holds
	// the embedded receiver in a field, and a pointer to a struct
	// holds it in a field cell. Either is found by looking for a
	// field whose value is of the receiver's zerolog type.
	for _, f := range recv.fields {
		for _, t := range f.points.tokens {
			if t >= 0 && zerologapi.TypeOf(ctx.e.objects[t].typ) == api.Recv {
				return f.clone()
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
func (ctx *fixpointContext) transferCall(st *domainState, instr ssa.Instruction, cc *ssa.CallCommon, mode transferCallMode) domainValue {
	plans := ctx.transferResolveCall(st, cc)
	if len(plans) == 1 {
		return ctx.transferApplyPlan(st, instr, cc, plans[0], mode)
	}
	// Several callees may run: apply each to a clone and join.
	joined := st.clone()
	result := domainBottomValue()
	for _, plan := range plans {
		clone := st.clone()
		val := ctx.transferApplyPlan(clone, instr, cc, plan, mode)
		result.joinInto(val)
		// The values of the clone are the caller's; only its
		// cells, provenances, concurrent objects and deferred
		// calls join back.
		clone.vals = nil
		joined.joinInto(ctx.e, clone, true)
	}
	st.cells, st.prov, st.concurrent, st.deferred = joined.cells, joined.prov, joined.concurrent, joined.deferred
	st.weakCells, st.weakProv = joined.weakCells, joined.weakProv
	st.weakID, st.weakShared = joined.weakID, true
	joined.weakShared = true
	return result
}

// transferApplyPlan applies one resolved call in state st.
func (ctx *fixpointContext) transferApplyPlan(st *domainState, instr ssa.Instruction, cc *ssa.CallCommon, plan transferCallPlan, mode transferCallMode) domainValue {
	e := ctx.e
	switch plan.kind {
	case transferCallKnown:
		e.recordCallEdge(ctx.fn, plan.fn)
		if mode == transferModeGo || mode == transferModeDefer {
			made := false
			for obj := range e.closureCreations {
				if e.objects[obj].fn == plan.fn {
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
					cur.joinInto(e, creation, true)
				} else {
					e.closureCreations[obj] = creation
				}
			}
		}
		if e.summaryJoinEntry(plan.fn, st, plan.args, plan.bindings) {
			e.dirty = true
		}
		if mode == transferModeGo {
			for obj := range e.transferReachableObjects(st, append(summaryCloneValues(plan.args), plan.bindings...), false, nil, 0) {
				st.concurrent[obj] = true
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
					e.writtenCells[ctx.fn] = make(map[domainCell]bool)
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
		return domainValue{fresh: domainFreshOnly, points: domainPointsTo{tokens: []domainToken{domainTokenUnknown}}}
	case transferCallDerivedContext:
		for _, arg := range plan.args {
			ctx.transferEscapeFuncs(st, arg)
		}
		return domainValue{fresh: domainOtherOnly, points: domainPointsTo{tokens: []domainToken{domainTokenUnknown}}}
	case transferCallPool:
		return ctx.transferPool(st, instr, plan)
	case transferCallBuiltin:
		return ctx.transferBuiltin(st, instr, cc, plan)
	default: // transferCallUnseen
		ctx.transferHavoc(st, plan)
		if mode == transferModeGo {
			for obj := range e.transferReachableObjects(st, plan.args, false, nil, 0) {
				st.concurrent[obj] = true
			}
		}
		return ctx.transferUnknownResult(instr, plan.result)
	}
}

// transferRegisterDeferred registers a defer statement in st. Its arguments
// are evaluated now; it runs at each return after it.
func (ctx *fixpointContext) transferRegisterDeferred(st *domainState, instr ssa.Instruction, cc *ssa.CallCommon) {
	action := &deferredSummaryAction{pos: cc.Pos(), cc: cc}
	for _, plan := range ctx.transferResolveCall(st, cc) {
		action.plans = append(action.plans, plan.clone())
	}
	if existing, ok := st.deferred[instr]; ok {
		existing.joinInto(action)
	} else {
		st.deferred[instr] = action
	}
	var roots []domainValue
	for _, plan := range action.plans {
		roots = append(roots, plan.recv, plan.recvAddr)
		roots = append(roots, plan.args...)
		roots = append(roots, plan.bindings...)
	}
	seenState := ctx.transferFilteredState(st, roots)
	if seen, ok := ctx.e.deferredSeen[instr]; ok {
		seen.state.joinInto(ctx.e, seenState, true)
		seen.action.joinInto(action)
	} else {
		ctx.e.deferredSeen[instr] = &summaryDeferredSeen{fn: ctx.fn, action: action.clone(), state: seenState}
	}
}

// transferApplyDeferredAction applies one deferred call at a return, in
// state st.
//
//declscope:shared // fixpoint.go use it across the abstract interpretation
func (ctx *fixpointContext) transferApplyDeferredAction(st *domainState, d *deferredSummaryAction) {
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
func (ctx *fixpointContext) transferHavoc(st *domainState, plan transferCallPlan) {
	e := ctx.e
	roots := summaryCloneValues(plan.args)
	if plan.hasRecv {
		roots = append(roots, plan.recv)
	}
	for _, root := range roots {
		ctx.transferEscapeFuncs(st, root)
	}
	reachable := e.transferReachableObjects(st, roots, false, nil, 0)
	for obj := range reachable {
		// A func literal in a cell it can reach escapes too, as
		// the address of a func variable passed to it does.
		for _, cell := range e.cellsByObj[obj] {
			if val, ok := st.cells[cell]; ok {
				ctx.transferEscapeFuncs(st, val)
			}
		}
	}
	for obj := range reachable {
		o := e.objects[obj]
		if !e.domainRelevantType(o.typ) {
			continue
		}
		if o.kind == domainObjectEvent || o.kind == domainObjectLogger || o.kind == domainObjectContext || o.unknown {
			ctx.transferWriteProv(st, obj, domainProvUnknown, false)
		}
		st.concurrent[obj] = true
		var cells []domainCell
		for _, cell := range e.cellsByObj[obj] {
			if _, ok := st.cells[cell]; ok {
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
			typ := e.cellTypes[cell]
			if typ == nil {
				typ = transferHavocCellType(o)
			}
			if !e.domainRelevantType(typ) {
				continue
			}
			e.registerCell(cell)
			unknown := e.domainUnknownValue(typ)
			joined := st.cells[cell].clone()
			joined.joinInto(unknown)
			st.cells[cell] = joined
			key := domainWeakKey{typeKey: e.objects[cell.obj].typeKey, path: cell.path}
			st.domainWeakCellWrite(key, cell.obj, unknown)
			ctx.writes.recordWeakCell(key, cell.obj)
			ctx.writes.cells[cell] = true
			if e.writtenCells[ctx.fn] == nil {
				e.writtenCells[ctx.fn] = make(map[domainCell]bool)
			}
			e.writtenCells[ctx.fn][cell] = true
		}
	}
}

// transferHavocCellType is the type of the base cell of an object
// whose cell type no store or load has recorded.
func transferHavocCellType(o domainObject) types.Type {
	if o.typ == nil {
		return types.Typ[types.UnsafePointer]
	}
	switch u := o.typ.Underlying().(type) {
	case *types.Pointer:
		return u.Elem()
	case *types.Slice:
		return u.Elem()
	case *types.Map:
		return u.Elem()
	case *types.Chan:
		return u.Elem()
	}
	return o.typ
}

// transferPool transfers sync.Pool Get and Put: the pool is a cell,
// its New function a summary applied at Get.
func (ctx *fixpointContext) transferPool(st *domainState, instr ssa.Instruction, plan transferCallPlan) domainValue {
	e := ctx.e
	result := domainBottomValue()
	for _, t := range plan.recv.points.tokens {
		if t < 0 {
			result.joinInto(ctx.transferUnknownResult(instr, plan.result))
			continue
		}
		base := e.transferCellOfAddr(int(t))
		cell := domainCell{obj: base.obj, path: domainFieldPath(base.path, "pool")}
		if plan.tf.Name() == "Put" {
			if len(plan.args) > 0 {
				ctx.transferStoreCell(st, cell, plan.args[0], types.Universe.Lookup("any").Type(), false, true)
				ctx.transferEscapeFuncs(st, plan.args[0])
			}
			continue
		}
		// Get reads the cell, and what New makes.
		result.joinInto(ctx.transferLoadCell(st, cell, plan.result))
		if newVal, ok := ctx.transferPoolNew(st, int(t)); ok {
			for _, nt := range newVal.points.tokens {
				if nt >= 0 && e.objects[nt].kind == domainObjectFunc {
					fn := e.objects[nt].fn
					bindings := ctx.transferBindingsOf(st, int(nt))
					if e.summaryJoinEntry(fn, st, nil, bindings) {
						e.dirty = true
					}
					result.joinInto(ctx.applySummary(st, fn, nil))
				}
			}
		}
	}
	if len(plan.recv.points.tokens) == 0 {
		return ctx.transferUnknownResult(instr, plan.result)
	}
	return result
}

// transferPoolNew is the New function held in a pool domainObject, if the
// analysis saw it stored there.
func (ctx *fixpointContext) transferPoolNew(st *domainState, obj int) (domainValue, bool) {
	e := ctx.e
	base := e.transferCellOfAddr(obj)
	typ := e.objects[obj].typ
	if ptr, isPtr := types.Unalias(typ).Underlying().(*types.Pointer); isPtr {
		typ = ptr.Elem()
	}
	if !domainIsComposite(typ) && zerologapi.TypeOf(typ) == zerologapi.TypeNone {
		// sync.Pool is a struct; find its New field.
		if styp, isStruct := types.Unalias(typ).Underlying().(*types.Struct); isStruct {
			for i := range styp.NumFields() {
				if styp.Field(i).Name() == "New" {
					cell := domainCell{obj: base.obj, path: domainFieldPath(base.path, strconv.Itoa(i))}
					if _, ok := st.cells[cell]; ok {
						return ctx.transferLoadCell(st, cell, styp.Field(i).Type()), true
					}
					return domainValue{}, false
				}
			}
		}
	}
	return domainValue{}, false
}

// transferBuiltin transfers a builtin call.
func (ctx *fixpointContext) transferBuiltin(st *domainState, instr ssa.Instruction, cc *ssa.CallCommon, plan transferCallPlan) domainValue {
	e := ctx.e
	switch plan.builtin {
	case "append":
		if len(plan.args) == 0 {
			return ctx.transferUnknownResult(instr, plan.result)
		}
		slice := plan.args[0].clone()
		elem := plan.result.Underlying().(*types.Slice).Elem()
		// Appending to a nil or unknown slice makes a new one.
		needsNew := len(slice.points.tokens) == 0
		for _, t := range slice.points.tokens {
			if t < 0 {
				needsNew = true
			}
		}
		if needsNew && instr != nil {
			obj := e.siteObj(instr, domainObjectCell, plan.result, ctx.transferLoopSite(instr))
			ctx.transferInitCell(st, domainCell{obj: obj, path: "*"}, elem, -1)
			slice.addToken(domainToken(obj))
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
		return domainValue{}
	case "clear":
		if len(plan.args) == 1 {
			for _, t := range plan.args[0].points.tokens {
				if t >= 0 {
					cell := domainCell{obj: int(t), path: "*"}
					if typ := e.cellTypes[cell]; typ != nil {
						ctx.transferStoreCell(st, cell, e.domainZeroValue(typ, -1), typ, false, true)
					}
				}
			}
		}
		return domainValue{}
	case "delete", "close", "len", "cap", "real", "imag", "complex", "min", "max":
		return domainValue{}
	case "print", "println":
		for _, arg := range plan.args {
			ctx.transferEscapeFuncs(st, arg)
		}
		return domainValue{}
	case "recover":
		return ctx.transferUnknownResult(instr, plan.result)
	default:
		ctx.transferHavoc(st, plan)
		return ctx.transferUnknownResult(instr, plan.result)
	}
}

// transferZerolog transfers a zerolog call by what Classify says
// of it. instr is the call, go or defer statement it runs in, or
// nil for a deferred call applied at a return, whose verdict is
// recorded against the defer statement by the caller through
// plan's position in ctx.deferredInstr.
func (ctx *fixpointContext) transferZerolog(st *domainState, instr ssa.Instruction, cc *ssa.CallCommon, plan transferCallPlan, mode transferCallMode) domainValue {
	api := plan.api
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
				st: ctx.transferFilteredState(st, []domainValue{plan.recv, plan.recvAddr}),
			})
		} else if instr != nil {
			ctx.checkRecord(instr, false, report)
		} else {
			ctx.transferRecordDeferred(cc, false, report)
		}
		return domainValue{}
	case zerologapi.KindDirectLog:
		report := true
		if plan.hasRecv {
			report = ctx.transferVerdictRecv(plan, st, mode != transferModeCall)
		}
		if mode == transferModeGo && instr != nil {
			ctx.goChecks = append(ctx.goChecks, fixpointGoCheck{
				instr: instr, direct: true, plan: plan.clone(),
				st: ctx.transferFilteredState(st, []domainValue{plan.recv, plan.recvAddr}),
			})
		} else if instr != nil {
			ctx.checkRecord(instr, true, report)
		} else {
			ctx.transferRecordDeferred(cc, true, report)
		}
		if plan.result != nil {
			return ctx.transferUnknownResult(instr, plan.result)
		}
		return domainValue{}
	case zerologapi.KindSource:
		return ctx.transferSource(st, instr, plan, mode)
	case zerologapi.KindNil:
		// Discard disables its receiver and returns nil. Where
		// the receiver must hold one exact object, its
		// provenance is replaced by disabled alone; otherwise
		// disabled joins it and, as a weak write, its aliases.
		strong := mode != transferModeGo && ctx.transferStrongProv(st, plan)
		for _, t := range plan.recv.points.tokens {
			if t >= 0 {
				ctx.transferWriteProv(st, int(t), domainProvDisabled, strong)
			}
		}
		return domainTokenValue(domainTokenNil)
	case zerologapi.KindInPlaceUpdate:
		ctx.transferUpdateContext(st, instr, plan)
		return domainValue{}
	default:
		// A chain or handoff, and a zerolog function that makes a
		// value of a zerolog type, such as zerolog.New, Nop, Dict
		// and the global logger functions of zerolog/log.
		if api.Result == zerologapi.TypeNone {
			if plan.result != nil {
				return ctx.transferUnknownResult(instr, plan.result)
			}
			return domainValue{}
		}
		if api.SameAsRecv {
			return plan.recv.clone()
		}
		prov := domainProvNone
		if plan.hasRecv {
			prov = ctx.transferRecvProv(st, plan.recv, api.Keeps)
		}
		return ctx.transferMakeZerologValue(st, instr, api.Result, plan.result, prov, plan.recv)
	}
}

// transferVerdictRecv is the verdict on a plan's receiver. A pointer
// receiver is read through at the call, so a deferred or goroutine
// call sees what the pointer holds then, not at registration.
//
//declscope:shared // fixpoint.go use it across the abstract interpretation
func (ctx *fixpointContext) transferVerdictRecv(plan transferCallPlan, st *domainState, reload bool) bool {
	recv := plan.recv
	if reload && plan.recvType != nil && len(plan.recvAddr.points.tokens) > 0 {
		recv = ctx.transferLoad(st, plan.recvAddr, plan.recvType)
		if plan.tf != nil {
			recv = ctx.transferResolveEmbeddedValue(st, recv, plan.tf, plan.api)
		}
		return ctx.e.checkVerdict(recv, st)
	}
	if plan.recvVal != nil {
		if ptr, isPtr := types.Unalias(plan.recvVal.Type()).Underlying().(*types.Pointer); isPtr {
			if zerologapi.TypeOf(ptr.Elem()) == zerologapi.TypeLogger {
				recv = ctx.transferLoad(st, recv, ptr.Elem())
			}
		}
	} else if plan.api.Recv == zerologapi.TypeLogger {
		// A bound method on a Logger pointer: the receiver is
		// read through at the call, as above.
		for _, t := range recv.points.tokens {
			if t < 0 {
				continue
			}
			if ptr, isPtr := types.Unalias(ctx.e.objects[t].typ).Underlying().(*types.Pointer); isPtr &&
				zerologapi.TypeOf(ptr.Elem()) == zerologapi.TypeLogger {
				recv = ctx.transferLoad(st, recv, ptr.Elem())
				break
			}
		}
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
func (ctx *fixpointContext) transferRecvProv(st *domainState, recv domainValue, keeps zerologapi.Sources) domainProv {
	e := ctx.e
	var prov domainProv
	for _, t := range recv.points.tokens {
		switch t {
		case domainTokenNil:
			prov |= domainProvDisabled
		case domainTokenUnknown:
			prov |= domainKeepsProv(domainProvUnknown, keeps)
		default:
			prov |= domainKeepsProv(e.domainProvOf(st, int(t)), keeps)
		}
	}
	if prov == 0 {
		prov = domainProvNone
	}
	return prov
}

// transferMakeZerologValue makes the event, Logger or Context domainObject of a
// call site, with provenance prov, and returns its value. Where an
// earlier instance of the site is kept live, prov joins the site
// domainObject's provenance; otherwise it replaces it. A receiver that
// may be nil makes a value that may be nil.
func (ctx *fixpointContext) transferMakeZerologValue(st *domainState, instr ssa.Instruction, result zerologapi.Type, resultType types.Type, prov domainProv, recv domainValue) domainValue {
	e := ctx.e
	kind := domainObjectEvent
	switch result {
	case zerologapi.TypeLogger:
		kind = domainObjectLogger
	case zerologapi.TypeContext:
		kind = domainObjectContext
	}
	if instr == nil {
		// A deferred call applied at a return makes its value
		// there; the site is the defer statement, which the
		// caller keeps in ctx.deferredInstr.
		instr = ctx.deferredInstr
	}
	if instr == nil {
		return e.domainUnknownValue(resultType)
	}
	obj := e.siteObj(instr, kind, resultType, ctx.transferLoopSite(instr))
	if e.objects[obj].loop && ctx.transferOtherLiveReference(st, obj, nil) {
		st.prov[obj] = e.domainOwnProvOf(st, obj) | prov
	} else {
		st.prov[obj] = prov
	}
	ctx.writes.prov[obj] = true
	val := domainObjectValue(obj)
	if recv.hasToken(domainTokenNil) && len(recv.points.tokens) > 1 {
		val.addToken(domainTokenNil)
	}
	if len(recv.points.tokens) == 1 && recv.hasToken(domainTokenNil) {
		return domainTokenValue(domainTokenNil)
	}
	return val
}

// transferSource transfers a Ctx call.
func (ctx *fixpointContext) transferSource(st *domainState, instr ssa.Instruction, plan transferCallPlan, mode transferCallMode) domainValue {
	api := plan.api
	fresh := domainFreshness(0)
	if len(plan.args) > 0 {
		fresh = plan.args[0].fresh
	}
	prov := domainSourceProv(api.Source, fresh)
	switch api.Recv {
	case zerologapi.TypeEvent:
		// Event.Ctx writes the objects its receiver may hold, in
		// place, and returns its receiver.
		strong := mode != transferModeGo && ctx.transferStrongProv(st, plan)
		for _, t := range plan.recv.points.tokens {
			if t < 0 {
				continue
			}
			if strong {
				// Disabled is kept: a disabled event that gets a
				// context still logs nothing.
				ctx.transferWriteProv(st, int(t),
					prov|(ctx.e.domainOwnProvOf(st, int(t))&domainProvDisabled), true)
			} else {
				ctx.transferWriteProv(st, int(t), prov, false)
			}
		}
		return plan.recv.clone()
	case zerologapi.TypeContext:
		// Context.Ctx makes a Context whose Logger carries the
		// context, joined with what the receiver already had.
		kept := ctx.transferRecvProv(st, plan.recv, api.Keeps)
		kept &^= domainProvNone | domainProvFresh | domainProvUnknown
		return ctx.transferMakeZerologValue(st, instr, api.Result, plan.result, kept|prov, plan.recv)
	default:
		// zerolog.Ctx or log.Ctx: the Logger stored in the
		// context, or a fresh one.
		return ctx.transferMakeZerologValue(st, instr, api.Result, plan.result, prov, domainValue{})
	}
}

// transferStrongProv reports whether an in-place call may replace
// the provenance of its receiver's object: the receiver holds
// exactly that one object, and the object is exact as a cell of
// it would be (transferExactObject).
func (ctx *fixpointContext) transferStrongProv(st *domainState, plan transferCallPlan) bool {
	if len(plan.recv.points.tokens) != 1 {
		return false
	}
	t := plan.recv.points.tokens[0]
	return t >= 0 && ctx.transferExactObject(st, int(t), plan.recvVal)
}

// transferUpdateContext transfers Logger.UpdateContext: the func
// it is given runs on a Context of the Logger, and what
// Context.Ctx sets in it is dropped, so the Logger keeps the
// provenance it had.
func (ctx *fixpointContext) transferUpdateContext(st *domainState, instr ssa.Instruction, plan transferCallPlan) {
	e := ctx.e
	if len(plan.args) == 0 {
		return
	}
	prov := ctx.transferRecvProv(st, plan.recv, zerologapi.AllSources)
	contextVal := ctx.transferMakeZerologValue(st, instr, zerologapi.TypeContext,
		types.Universe.Lookup("any").Type(), prov, plan.recv)
	// The callback is a func value: apply each literal it may hold
	// with the Context as its argument. A callback the analysis
	// cannot see changes the Logger in place from a Context it
	// does not name, so the Logger and its aliases join unknown.
	ran := false
	for _, t := range plan.args[0].points.tokens {
		if t >= 0 && e.objects[t].kind == domainObjectFunc {
			fn := e.objects[t].fn
			bindings := ctx.transferBindingsOf(st, int(t))
			if e.summaryJoinEntry(fn, st, []domainValue{contextVal}, bindings) {
				e.dirty = true
			}
			ctx.applySummary(st, fn, nil)
			ran = true
		}
	}
	if !ran {
		ctx.transferEscapeFuncs(st, plan.args[0])
		for _, t := range plan.recv.points.tokens {
			if t >= 0 {
				ctx.transferWriteProv(st, int(t), domainProvUnknown, false)
			}
		}
	}
}
