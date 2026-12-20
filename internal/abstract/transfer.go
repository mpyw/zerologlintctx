package abstract

import (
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
	e := ctx.e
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
		st.vals[phi] = val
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
	_ = e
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
				if _, hasNil := val.tokens[domainTokenNil]; !hasNil && len(val.tokens) > 0 {
					return nil // v cannot be nil here
				}
				val.tokens = map[int]bool{domainTokenNil: true}
			} else {
				delete(val.tokens, domainTokenNil)
				if len(val.tokens) == 0 {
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
		if val, ok := st.vals[cond]; ok && val.hasConst {
			return val.constStr == "true", true
		}
	}
	return false, false
}

// transferReturn applies the deferred calls registered in st, in
// reverse order of their defer statements, and records the return.
func (ctx *fixpointContext) transferReturn(st *domainState, instr *ssa.Return) {
	ctx.transferApplyDeferred(st)
	ctx.transferJoinEscapedAtReturn(st)
	ctx.returnStates = append(ctx.returnStates, st.clone())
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
		creation, ok := e.closureCreations[obj]
		if !ok {
			continue
		}
		// Only literals made in this function.
		madeHere := false
		for v := range creation.vals {
			if v.Parent() == ctx.fn {
				madeHere = true
				break
			}
		}
		if !madeHere {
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
				args[i] = e.domainUnknownValue(param.Type())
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
				params[i] = e.domainUnknownValue(param.Type())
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
		return domainTokenValue(ctx.e.globalObj(v))
	case *ssa.Function:
		return domainTokenValue(ctx.e.funcObj(v))
	case *ssa.Builtin:
		return domainValue{tokens: map[int]bool{domainTokenUnknown: true}}
	}
	return ctx.e.domainUnknownValue(v.Type())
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
	v := domainValue{constStr: c.Value.String(), hasConst: true}
	if c.Value.Kind() == constant.Int {
		if n, ok := constant.Int64Val(c.Value); ok {
			v.constInt = n
		} else {
			v.hasConst = false
		}
	}
	if c.Value.Kind() == constant.Bool {
		v.constStr = strconv.FormatBool(constant.BoolVal(c.Value))
	}
	return v
}

// transferSetResult records the result of instr in st.
func (ctx *fixpointContext) transferSetResult(st *domainState, instr ssa.Instruction, val domainValue) {
	if v, isValue := instr.(ssa.Value); isValue {
		st.vals[v] = val
	}
}

// transferLoopSite reports whether instr is in a loop of its function.
func (ctx *fixpointContext) transferLoopSite(instr ssa.Instruction) bool {
	return ctx.info.loopBlock[ctx.block.Index]
}

// transfer transfers one instruction that is not a terminator.
func (ctx *fixpointContext) transferInstruction(st *domainState, instr ssa.Instruction) {
	e := ctx.e
	switch instr := instr.(type) {
	case *ssa.Alloc:
		obj := e.siteObj(instr, domainObjectCell, instr.Type(), ctx.transferLoopSite(instr))
		elem := instr.Type().Underlying().(*types.Pointer).Elem()
		ctx.transferInitCell(st, domainCell{obj: obj}, elem, obj)
		ctx.transferSetResult(st, instr, domainTokenValue(obj))
	case *ssa.MakeSlice:
		obj := e.siteObj(instr, domainObjectCell, instr.Type(), ctx.transferLoopSite(instr))
		ctx.transferInitCell(st, domainCell{obj: obj, path: "*"}, instr.Type().Underlying().(*types.Slice).Elem(), -1)
		ctx.transferSetResult(st, instr, domainTokenValue(obj))
	case *ssa.MakeMap:
		obj := e.siteObj(instr, domainObjectCell, instr.Type(), ctx.transferLoopSite(instr))
		ctx.transferInitCell(st, domainCell{obj: obj, path: "*"}, instr.Type().Underlying().(*types.Map).Elem(), -1)
		ctx.transferSetResult(st, instr, domainTokenValue(obj))
	case *ssa.MakeChan:
		obj := e.siteObj(instr, domainObjectCell, instr.Type(), ctx.transferLoopSite(instr))
		ctx.transferInitCell(st, domainCell{obj: obj, path: "*"}, instr.Type().Underlying().(*types.Chan).Elem(), -1)
		ctx.transferSetResult(st, instr, domainTokenValue(obj))
	case *ssa.MakeClosure:
		fn := instr.Fn.(*ssa.Function)
		e.recordCallEdge(ctx.fn, fn)
		obj := e.closureObj(instr, fn, ctx.transferLoopSite(instr))
		for i, binding := range instr.Bindings {
			cell := domainCell{obj: obj, path: "bind" + strconv.Itoa(i)}
			e.cellTypes[cell] = binding.Type()
			ctx.transferStoreCell(st, cell, ctx.transferValue(st, binding), binding.Type(), true)
		}
		if cur, ok := e.closureCreations[obj]; ok {
			cur.joinInto(st)
		} else {
			e.closureCreations[obj] = st.clone()
		}
		ctx.transferSetResult(st, instr, domainTokenValue(obj))
	case *ssa.MakeInterface, *ssa.ChangeInterface, *ssa.ChangeType,
		*ssa.Convert, *ssa.MultiConvert, *ssa.SliceToArrayPointer:
		x := instr.Operands(nil)[0]
		val := ctx.transferValue(st, *x)
		if v, isValue := instr.(ssa.Value); isValue && zerologapi.IsContextType(v.Type()) && val.fresh == 0 {
			val.fresh = domainOtherOnly
		}
		ctx.transferSetResult(st, instr, val)
	case *ssa.TypeAssert:
		val := domainValue{fields: map[int]*domainValue{}}
		x := ctx.transferValue(st, instr.X)
		val.fields[0] = &x
		ok := domainValue{}
		val.fields[1] = &ok
		ctx.transferSetResult(st, instr, val)
	case *ssa.Extract:
		tuple := ctx.transferValue(st, instr.Tuple)
		if f, ok := tuple.fields[instr.Index]; ok {
			ctx.transferSetResult(st, instr, f.clone())
		} else {
			ctx.transferSetResult(st, instr, e.domainUnknownValue(instr.Type()))
		}
	case *ssa.Field:
		x := ctx.transferValue(st, instr.X)
		if f, ok := x.fields[instr.Field]; ok {
			ctx.transferSetResult(st, instr, f.clone())
		} else {
			ctx.transferSetResult(st, instr, e.domainUnknownValue(instr.Type()))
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
			val = e.domainUnknownValue(instr.Type())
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
		ctx.transferSetResult(st, instr, ctx.transferValue(st, instr.X))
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
			ctx.transferSetResult(st, instr, e.domainUnknownValue(v.Type()))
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
	if x.hasConst && y.hasConst {
		switch instr.Op {
		case token.ADD, token.SUB, token.MUL, token.QUO, token.REM,
			token.AND, token.OR, token.XOR, token.SHL, token.SHR, token.AND_NOT:
			var n int64
			switch instr.Op {
			case token.ADD:
				n = x.constInt + y.constInt
			case token.SUB:
				n = x.constInt - y.constInt
			case token.MUL:
				n = x.constInt * y.constInt
			case token.QUO:
				if y.constInt == 0 {
					return domainValue{}
				}
				n = x.constInt / y.constInt
			case token.REM:
				if y.constInt == 0 {
					return domainValue{}
				}
				n = x.constInt % y.constInt
			case token.AND:
				n = x.constInt & y.constInt
			case token.OR:
				n = x.constInt | y.constInt
			case token.XOR:
				n = x.constInt ^ y.constInt
			case token.SHL:
				n = x.constInt << y.constInt
			case token.SHR:
				n = x.constInt >> y.constInt
			case token.AND_NOT:
				n = x.constInt &^ y.constInt
			}
			return domainValue{constStr: strconv.FormatInt(n, 10), constInt: n, hasConst: true}
		case token.EQL, token.NEQ, token.LSS, token.LEQ, token.GTR, token.GEQ:
			var holds bool
			switch instr.Op {
			case token.EQL:
				holds = x.constStr == y.constStr
			case token.NEQ:
				holds = x.constStr != y.constStr
			case token.LSS:
				holds = x.constInt < y.constInt
			case token.LEQ:
				holds = x.constInt <= y.constInt
			case token.GTR:
				holds = x.constInt > y.constInt
			case token.GEQ:
				holds = x.constInt >= y.constInt
			}
			return domainValue{constStr: strconv.FormatBool(holds), hasConst: true}
		}
	}
	if _, isPtr := instr.Type().Underlying().(*types.Pointer); isPtr {
		return ctx.e.domainUnknownValue(instr.Type())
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
		if x := ctx.transferValue(st, instr.X); x.hasConst {
			return domainValue{constStr: strconv.FormatBool(x.constStr != "true"), hasConst: true}
		}
	case token.SUB:
		if x := ctx.transferValue(st, instr.X); x.hasConst {
			return domainValue{constStr: strconv.FormatInt(-x.constInt, 10), constInt: -x.constInt, hasConst: true}
		}
	case token.XOR:
		if x := ctx.transferValue(st, instr.X); x.hasConst {
			return domainValue{constStr: strconv.FormatInt(^x.constInt, 10), constInt: ^x.constInt, hasConst: true}
		}
	}
	if _, isPtr := instr.Type().Underlying().(*types.Pointer); isPtr {
		return ctx.e.domainUnknownValue(instr.Type())
	}
	return domainValue{}
}

// transferConstIndex is the constant index of an index value, if it has one.
func (ctx *fixpointContext) transferConstIndex(st *domainState, index ssa.Value) (int, bool) {
	val := ctx.transferValue(st, index)
	if val.hasConst && val.constInt >= 0 && val.constInt < 1<<20 {
		return int(val.constInt), true
	}
	return 0, false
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
		ctx.transferStoreCell(st, cell, zero, typ, false)
		return
	}
	ctx.transferStoreCell(st, cell, zero, typ, true)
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
	for t := range addr.tokens {
		seen = true
		switch t {
		case domainTokenNil:
			// A load of nil panics; it gives nothing.
		case domainTokenUnknown:
			val.joinInto(e.domainUnknownValue(typ))
		default:
			val.joinInto(ctx.transferLoadCell(st, e.transferCellOfAddr(t), typ))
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
	for t := range x.tokens {
		seen = true
		switch t {
		case domainTokenNil:
			val.joinInto(e.domainZeroValue(typ, -1))
		case domainTokenUnknown:
			val.joinInto(e.domainUnknownValue(typ))
		default:
			val.joinInto(ctx.transferLoadCell(st, domainCell{obj: t, path: "*"}, typ))
		}
	}
	if !seen {
		return e.domainUnknownValue(typ)
	}
	return val
}

// transferLoadCell reads a cell. A cell no store has reached holds the zero
// value for an domainObject the analysis made, and an unknown value for
// an unknown object, a global, or a cell of one.
func (ctx *fixpointContext) transferLoadCell(st *domainState, cell domainCell, typ types.Type) domainValue {
	e := ctx.e
	if domainIsComposite(typ) {
		// Assemble the fields from their cells when any is there.
		fields := domainFieldTypes(typ)
		val := domainValue{fields: make(map[int]*domainValue)}
		any := false
		for i, ft := range fields {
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
	if cur, ok := st.cells[cell]; ok {
		val := cur.clone()
		// A constant-index element also holds what a store at a
		// computed index put in the summary cell.
		if sibling, ok := transferSummarySibling(cell); ok {
			if functionSummary, ok := st.cells[sibling]; ok {
				val.joinInto(functionSummary)
			}
		}
		return val
	}
	obj := e.objects[cell.obj]
	if obj.unknown || obj.global {
		// Materialize the cell: what it holds is kept, and a
		// later weak store or strong update must see it.
		val := e.domainUnknownValue(typ)
		st.cells[cell] = val.clone()
		return val
	}
	if sibling, ok := transferSummarySibling(cell); ok {
		if summary, ok := st.cells[sibling]; ok {
			val := summary.clone()
			val.joinInto(e.domainZeroValue(typ, -1))
			return val
		}
	}
	site := cell.obj
	if cell.path != "" {
		site = e.addrObj(cell.obj, cell.path, typ)
	}
	return e.domainZeroValue(typ, site)
}

// store writes val to the addresses addr may hold. The store is
// strong only where the target is one exact cell (see the
// prototype decisions in docs/REDESIGN.md); everywhere else weak.
func (ctx *fixpointContext) transferStore(st *domainState, addr domainValue, addrVal ssa.Value, val domainValue, typ types.Type) {
	e := ctx.e
	targets := make([]domainCell, 0, len(addr.tokens))
	for t := range addr.tokens {
		switch t {
		case domainTokenNil:
		case domainTokenUnknown:
			targets = append(targets, domainCell{obj: e.unknownObj(transferAddrType(addrVal))})
		default:
			targets = append(targets, e.transferCellOfAddr(t))
		}
	}
	strong := len(targets) == 1 && ctx.transferExactCell(st, targets[0], addrVal)
	for _, cell := range targets {
		ctx.transferStoreCell(st, cell, val, typ, strong)
	}
	// A value stored where another function or goroutine may read
	// it escapes: a func literal there is seeded unknown.
	if len(targets) == 0 || !strong || e.objects[targets[0].obj].global {
		ctx.transferEscapeFuncs(st, val)
		// What is stored where unseen code may write through it
		// is havoced, as an unseen call would: the address of a
		// local stored in an unknown holder may be written
		// through by anyone who reads the holder.
		unknownTarget := len(targets) == 0
		for _, cell := range targets {
			if e.objects[cell.obj].unknown || e.objects[cell.obj].global {
				unknownTarget = true
			}
		}
		if unknownTarget {
			ctx.transferHavoc(st, transferCallPlan{args: []domainValue{val}})
		}
	}
}

// transferAddrType is the type of an address value, for its unknown object.
func transferAddrType(v ssa.Value) types.Type {
	if v == nil {
		return types.Typ[types.UnsafePointer]
	}
	return v.Type()
}

// transferExactCell reports whether a store to cell may replace it.
func (ctx *fixpointContext) transferExactCell(st *domainState, cell domainCell, addrVal ssa.Value) bool {
	e := ctx.e
	obj := e.objects[cell.obj]
	if obj.unknown || obj.global || cell.isSummary() || st.concurrent[cell.obj] {
		return false
	}
	if obj.loop && ctx.transferOtherLiveReference(st, cell.obj, addrVal) {
		return false
	}
	return true
}

// transferStoreElem writes val to the element cell of a slice, map or
// channel value, weakly: a summary cell stands for many elements.
func (ctx *fixpointContext) transferStoreElem(st *domainState, x, val domainValue, typ types.Type) {
	for t := range x.tokens {
		if t >= 0 {
			ctx.transferStoreCell(st, domainCell{obj: t, path: "*"}, val, typ, false)
		}
	}
	ctx.transferEscapeFuncs(st, val)
}

// transferStoreCell writes val to cell, replacing it when strong and
// joining otherwise. A composite value is distributed to the cells
// of its fields.
func (ctx *fixpointContext) transferStoreCell(st *domainState, cell domainCell, val domainValue, typ types.Type, strong bool) {
	e := ctx.e
	e.cellTypes[cell] = typ
	ctx.writes.cells[cell] = true
	if transferIsSummaryPath(cell.path) {
		// A store at a computed index may write any element:
		// it joins the constant-index cells already there.
		for sibling := range st.cells {
			if sibling.obj == cell.obj && sibling != cell && transferIsConstSibling(cell, sibling) {
				ctx.transferStoreCell(st, sibling, val, typ, false)
			}
		}
	}
	if domainIsComposite(typ) {
		for i, ft := range domainFieldTypes(typ) {
			sub := domainCell{obj: cell.obj, path: domainFieldPath(cell.path, strconv.Itoa(i))}
			f := e.domainZeroValue(ft, -1)
			if field, ok := val.fields[i]; ok {
				f = *field
			}
			ctx.transferStoreCell(st, sub, f, ft, strong)
		}
		return
	}
	if strong {
		st.cells[cell] = val.clone()
		return
	}
	if cur, ok := st.cells[cell]; ok {
		joined := cur.clone()
		joined.joinInto(val)
		st.cells[cell] = joined
	} else {
		// A weak store joins what the cell held before any store
		// the analysis saw: the zero value of a made domainObject, an
		// unknown value of an unknown object or a global.
		joined := ctx.transferLoadCell(st, cell, typ)
		joined.joinInto(val)
		st.cells[cell] = joined
	}
}

// transferIsSummaryPath reports whether the last selection of path is the
// functionSummary "*".
func transferIsSummaryPath(path string) bool {
	return path == "*" || len(path) > 2 && path[len(path)-2:] == ".*"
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
	for t := range x.tokens {
		switch t {
		case domainTokenNil:
			val.joinInto(domainTokenValue(domainTokenNil))
		case domainTokenUnknown:
			base := e.unknownObj(xType)
			val.joinInto(domainTokenValue(e.addrObj(base, strconv.Itoa(field), resultType)))
		default:
			base := e.transferCellOfAddr(t)
			path := domainFieldPath(base.path, strconv.Itoa(field))
			val.joinInto(domainTokenValue(e.addrObj(base.obj, path, resultType)))
		}
	}
	if len(x.tokens) == 0 {
		return e.domainUnknownValue(resultType)
	}
	return val
}

// transferElemAddr is the address of an element of the slices or arrays x
// may hold, at the index path sel.
func (ctx *fixpointContext) transferElemAddr(st *domainState, x domainValue, xType types.Type, sel string, resultType types.Type) domainValue {
	e := ctx.e
	val := domainBottomValue()
	for t := range x.tokens {
		switch t {
		case domainTokenNil:
			val.joinInto(domainTokenValue(domainTokenNil))
		case domainTokenUnknown:
			base := e.unknownObj(xType)
			val.joinInto(domainTokenValue(e.addrObj(base, sel, resultType)))
		default:
			base := e.transferCellOfAddr(t)
			path := domainFieldPath(base.path, sel)
			// An element of a slice object is at its functionSummary or
			// constant-index cell, not under its deref cell.
			if base.path == "" && e.objects[t].kind == domainObjectCell {
				path = sel
			}
			val.joinInto(domainTokenValue(e.addrObj(base.obj, path, resultType)))
		}
	}
	if len(x.tokens) == 0 {
		return e.domainUnknownValue(resultType)
	}
	return val
}

// transferReachableObjects is the set of objects reachable from roots in
// st, through the cells of reachable objects. The cells of global
// and unknown objects in st are roots too: what they hold is kept
// whether or not a live value names them.
func (e *fixpointEngine) transferReachableObjects(st *domainState, roots []domainValue) map[int]bool {
	seen := make(map[int]bool)
	var queue []int
	var add func(val domainValue)
	add = func(val domainValue) {
		for t := range val.tokens {
			if t >= 0 && !seen[t] {
				seen[t] = true
				queue = append(queue, t)
			}
		}
		for _, f := range val.fields {
			add(*f)
		}
	}
	for _, root := range roots {
		add(root)
	}
	for cell, val := range st.cells {
		if e.objects[cell.obj].global || e.objects[cell.obj].unknown {
			if !seen[cell.obj] {
				seen[cell.obj] = true
				queue = append(queue, cell.obj)
			}
			add(val)
		}
	}
	cellsByObj := make(map[int][]domainCell)
	for cell := range st.cells {
		cellsByObj[cell.obj] = append(cellsByObj[cell.obj], cell)
	}
	for len(queue) > 0 {
		obj := queue[len(queue)-1]
		queue = queue[:len(queue)-1]
		if e.objects[obj].kind == domainObjectAddr {
			base := e.objects[obj].addrBase
			if !seen[base] {
				seen[base] = true
				queue = append(queue, base)
			}
		}
		for _, cell := range cellsByObj[obj] {
			add(st.cells[cell])
		}
	}
	return seen
}

// transferOtherLiveReference reports whether obj is reachable in st from a
// live value other than exclude, a deferred call, or a global or
// unknown cell: an instance of it may be kept from an earlier
// iteration or call.
func (ctx *fixpointContext) transferOtherLiveReference(st *domainState, obj int, exclude ssa.Value) bool {
	var roots []domainValue
	for v, val := range st.vals {
		if v != exclude {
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
	return ctx.e.transferReachableObjects(st, roots)[obj]
}

// transferEscapeFuncs seeds every func literal in val with an unknown
// entry, in the state st, and joins its writes into st as
// interference: it may run at any later point.
func (ctx *fixpointContext) transferEscapeFuncs(st *domainState, val domainValue) {
	e := ctx.e
	for t := range val.tokens {
		if t < 0 || e.objects[t].kind != domainObjectFunc {
			continue
		}
		fn := e.objects[t].fn
		if fn == nil {
			continue
		}
		e.escaped[t] = true
		e.recordCallEdge(ctx.fn, fn)
		bindings := ctx.transferBindingsOf(st, t)
		// The objects it captured may be written concurrently.
		for obj := range e.transferReachableObjects(st, bindings) {
			st.concurrent[obj] = true
		}
		args := make([]domainValue, len(fn.Params))
		for i, param := range fn.Params {
			args[i] = e.domainUnknownValue(param.Type())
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
	e := ctx.e
	sum := e.summaries[fn]
	if sum == nil || sum.exit == nil || sum.exit.bottom {
		return
	}
	for cell := range sum.mayCells {
		if val, ok := sum.exit.cells[cell]; ok {
			e.summaryJoinCell(st, cell, val)
			ctx.writes.cells[cell] = true
		}
	}
	for obj := range sum.mayProv {
		st.prov[obj] = e.domainProvOf(st, obj) | e.domainProvOf(sum.exit, obj)
		ctx.writes.prov[obj] = true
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
			changed = true
		} else {
			joined := p.recv.clone()
			joined.joinInto(o.recv)
			if !joined.equal(p.recv) {
				p.recv = joined
				changed = true
			}
		}
	}
	return changed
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
		for t := range recv.tokens {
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
	unseen := len(callee.tokens) == 0
	for t := range callee.tokens {
		switch {
		case t == domainTokenNil:
		case t == domainTokenUnknown:
			unseen = true
		case e.objects[t].kind == domainObjectFunc:
			fn := e.objects[t].fn
			bindings := ctx.transferBindingsOf(st, t)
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
	if fn == nil || fn.Synthetic == "" || fn.Object() != nil {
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
				} else if len(args) > 0 {
					plan.recv, plan.hasRecv = args[0], true
					plan.recvVal = cc.Args[0]
					plan.recv = ctx.transferResolveEmbedded(st, cc.Args[0], plan.recv, tf, api)
					plan.args = args[1:]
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
		for t := range f.tokens {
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
		joined.joinInto(clone)
	}
	st.cells, st.prov, st.concurrent, st.deferred = joined.cells, joined.prov, joined.concurrent, joined.deferred
	return result
}

// transferApplyPlan applies one resolved call in state st.
func (ctx *fixpointContext) transferApplyPlan(st *domainState, instr ssa.Instruction, cc *ssa.CallCommon, plan transferCallPlan, mode transferCallMode) domainValue {
	e := ctx.e
	switch plan.kind {
	case transferCallKnown:
		e.recordCallEdge(ctx.fn, plan.fn)
		if mode == transferModeGo || mode == transferModeDefer {
			for obj := range e.closureCreations {
				if e.objects[obj].fn == plan.fn {
					e.escaped[obj] = true
				}
			}
		}
		if e.summaryJoinEntry(plan.fn, st, plan.args, plan.bindings) {
			e.dirty = true
		}
		if mode == transferModeGo {
			for obj := range e.transferReachableObjects(st, append(summaryCloneValues(plan.args), plan.bindings...)) {
				st.concurrent[obj] = true
			}
			ctx.transferApplyInterference(st, plan.fn)
			return e.domainUnknownValue(plan.result)
		}
		result := e.applySummary(st, plan.fn)
		// The summary's writes are this block's writes too.
		if sum := e.summaries[plan.fn]; sum != nil {
			for cell := range sum.mayCells {
				ctx.writes.cells[cell] = true
			}
			for obj := range sum.mayProv {
				ctx.writes.prov[obj] = true
			}
		}
		return result
	case transferCallZerolog:
		return ctx.transferZerolog(st, instr, cc, plan, mode)
	case transferCallFreshContext:
		return domainValue{fresh: domainFreshOnly, tokens: map[int]bool{domainTokenUnknown: true}}
	case transferCallDerivedContext:
		for _, arg := range plan.args {
			ctx.transferEscapeFuncs(st, arg)
		}
		return domainValue{fresh: domainOtherOnly, tokens: map[int]bool{domainTokenUnknown: true}}
	case transferCallPool:
		return ctx.transferPool(st, instr, plan)
	case transferCallBuiltin:
		return ctx.transferBuiltin(st, instr, cc, plan)
	default: // transferCallUnseen
		ctx.transferHavoc(st, plan)
		if mode == transferModeGo {
			for obj := range e.transferReachableObjects(st, plan.args) {
				st.concurrent[obj] = true
			}
		}
		return e.domainUnknownValue(plan.result)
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
	if seen, ok := ctx.e.deferredSeen[instr]; ok {
		seen.state.joinInto(st)
		seen.action.joinInto(action)
	} else {
		ctx.e.deferredSeen[instr] = &summaryDeferredSeen{fn: ctx.fn, action: action.clone(), state: st.clone()}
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

// havoc is what an unseen call does to what it can reach: the
// objects and cells passed to it, and through them transitively,
// join unknown, and a func literal passed to it escapes.
func (ctx *fixpointContext) transferHavoc(st *domainState, plan transferCallPlan) {
	e := ctx.e
	roots := summaryCloneValues(plan.args)
	if plan.hasRecv {
		roots = append(roots, plan.recv)
	}
	for _, root := range roots {
		ctx.transferEscapeFuncs(st, root)
	}
	reachable := e.transferReachableObjects(st, roots)
	// A func literal in a cell it can reach escapes too, as the
	// address of a func variable passed to it does.
	for obj := range reachable {
		for _, cell := range e.transferCellsOf(obj) {
			if val, ok := st.cells[cell]; ok {
				ctx.transferEscapeFuncs(st, val)
			}
		}
	}
	for obj := range reachable {
		o := e.objects[obj]
		if o.kind == domainObjectEvent || o.kind == domainObjectLogger || o.kind == domainObjectContext || o.unknown {
			st.prov[obj] = e.domainProvOf(st, obj) | domainProvUnknown
			ctx.writes.prov[obj] = true
		}
		st.concurrent[obj] = true
		// The cells it may write join unknown.
		for _, cell := range e.transferCellsOf(obj) {
			typ := e.cellTypes[cell]
			if typ == nil {
				typ = types.Typ[types.UnsafePointer]
			}
			joined := ctx.transferLoadCell(st, cell, typ)
			joined.joinInto(e.domainUnknownValue(typ))
			st.cells[cell] = joined
			ctx.writes.cells[cell] = true
		}
	}
}

// transferCellsOf is the cells of an domainObject an unseen call may write: what
// it points to, its element cell, and its field cells.
func (e *fixpointEngine) transferCellsOf(obj int) []domainCell {
	o := e.objects[obj]
	var cells []domainCell
	seen := make(map[domainCell]bool)
	add := func(cell domainCell, typ types.Type) {
		if !seen[cell] {
			seen[cell] = true
			cells = append(cells, cell)
			if e.cellTypes[cell] == nil && typ != nil {
				e.cellTypes[cell] = typ
			}
		}
	}
	base := e.transferCellOfAddr(obj)
	add(base, nil)
	switch u := o.typ.Underlying().(type) {
	case *types.Pointer:
		add(domainCell{obj: base.obj, path: base.path}, u.Elem())
		if domainIsComposite(u.Elem()) {
			for i, ft := range domainFieldTypes(u.Elem()) {
				add(domainCell{obj: base.obj, path: domainFieldPath(base.path, strconv.Itoa(i))}, ft)
			}
		}
	case *types.Slice:
		add(domainCell{obj: obj, path: "*"}, u.Elem())
	case *types.Map:
		add(domainCell{obj: obj, path: "*"}, u.Elem())
	case *types.Chan:
		add(domainCell{obj: obj, path: "*"}, u.Elem())
	}
	for cell := range e.cellTypes {
		if cell.obj == obj {
			add(cell, e.cellTypes[cell])
		}
	}
	return cells
}

// transferPool transfers sync.Pool Get and Put: the pool is a cell,
// its New function a summary applied at Get.
func (ctx *fixpointContext) transferPool(st *domainState, instr ssa.Instruction, plan transferCallPlan) domainValue {
	e := ctx.e
	result := domainBottomValue()
	for t := range plan.recv.tokens {
		if t < 0 {
			result.joinInto(e.domainUnknownValue(plan.result))
			continue
		}
		base := e.transferCellOfAddr(t)
		cell := domainCell{obj: base.obj, path: domainFieldPath(base.path, "pool")}
		if plan.tf.Name() == "Put" {
			if len(plan.args) > 0 {
				ctx.transferStoreCell(st, cell, plan.args[0], types.Universe.Lookup("any").Type(), false)
				ctx.transferEscapeFuncs(st, plan.args[0])
			}
			continue
		}
		// Get reads the cell, and what New makes.
		result.joinInto(ctx.transferLoadCell(st, cell, plan.result))
		if newVal, ok := ctx.transferPoolNew(st, t); ok {
			for nt := range newVal.tokens {
				if nt >= 0 && e.objects[nt].kind == domainObjectFunc {
					fn := e.objects[nt].fn
					bindings := ctx.transferBindingsOf(st, nt)
					if e.summaryJoinEntry(fn, st, nil, bindings) {
						e.dirty = true
					}
					result.joinInto(e.applySummary(st, fn))
				}
			}
		}
	}
	if len(plan.recv.tokens) == 0 {
		return e.domainUnknownValue(plan.result)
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
			return e.domainUnknownValue(plan.result)
		}
		slice := plan.args[0].clone()
		elem := plan.result.Underlying().(*types.Slice).Elem()
		// Appending to a nil or unknown slice makes a new one.
		needsNew := len(slice.tokens) == 0
		for t := range slice.tokens {
			if t < 0 {
				needsNew = true
			}
		}
		if needsNew && instr != nil {
			obj := e.siteObj(instr, domainObjectCell, plan.result, ctx.transferLoopSite(instr))
			ctx.transferInitCell(st, domainCell{obj: obj, path: "*"}, elem, -1)
			if slice.tokens == nil {
				slice.tokens = make(map[int]bool)
			}
			slice.tokens[obj] = true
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
			for t := range plan.args[0].tokens {
				if t >= 0 {
					cell := domainCell{obj: t, path: "*"}
					if typ := e.cellTypes[cell]; typ != nil {
						ctx.transferStoreCell(st, cell, e.domainZeroValue(typ, -1), typ, false)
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
		return e.domainUnknownValue(plan.result)
	default:
		ctx.transferHavoc(st, plan)
		return e.domainUnknownValue(plan.result)
	}
}

// transferZerolog transfers a zerolog call by what Classify says
// of it. instr is the call, go or defer statement it runs in, or
// nil for a deferred call applied at a return, whose verdict is
// recorded against the defer statement by the caller through
// plan's position in ctx.deferredInstr.
func (ctx *fixpointContext) transferZerolog(st *domainState, instr ssa.Instruction, cc *ssa.CallCommon, plan transferCallPlan, mode transferCallMode) domainValue {
	e := ctx.e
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
		report := ctx.transferVerdictRecv(plan, st)
		if mode == transferModeGo && instr != nil {
			ctx.goChecks = append(ctx.goChecks, fixpointGoCheck{
				instr: instr, direct: false, recv: plan.recv.clone(), st: st.clone(),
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
			report = ctx.transferVerdictRecv(plan, st)
		}
		if mode == transferModeGo && instr != nil {
			ctx.goChecks = append(ctx.goChecks, fixpointGoCheck{
				instr: instr, direct: true, recv: plan.recv.clone(), st: st.clone(),
			})
		} else if instr != nil {
			ctx.checkRecord(instr, true, report)
		} else {
			ctx.transferRecordDeferred(cc, true, report)
		}
		if plan.result != nil {
			return e.domainUnknownValue(plan.result)
		}
		return domainValue{}
	case zerologapi.KindSource:
		return ctx.transferSource(st, instr, plan, mode)
	case zerologapi.KindNil:
		// Discard disables its receiver and returns nil.
		for t := range plan.recv.tokens {
			if t >= 0 {
				st.prov[t] = e.domainProvOf(st, t) | domainProvDisabled
				ctx.writes.prov[t] = true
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
				return e.domainUnknownValue(plan.result)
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
func (ctx *fixpointContext) transferVerdictRecv(plan transferCallPlan, st *domainState) bool {
	recv := plan.recv
	if plan.recvVal != nil {
		if ptr, isPtr := types.Unalias(plan.recvVal.Type()).Underlying().(*types.Pointer); isPtr {
			if zerologapi.TypeOf(ptr.Elem()) == zerologapi.TypeLogger {
				recv = ctx.transferLoad(st, recv, ptr.Elem())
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
	for t := range recv.tokens {
		switch t {
		case domainTokenNil:
			prov |= domainProvDisabled
		case domainTokenUnknown:
			prov |= domainKeepsProv(domainProvUnknown, keeps)
		default:
			prov |= domainKeepsProv(e.domainProvOf(st, t), keeps)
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
		st.prov[obj] = e.domainProvOf(st, obj) | prov
	} else {
		st.prov[obj] = prov
	}
	ctx.writes.prov[obj] = true
	val := domainTokenValue(obj)
	if _, mayNil := recv.tokens[domainTokenNil]; mayNil && len(recv.tokens) > 1 {
		val.tokens[domainTokenNil] = true
	}
	if len(recv.tokens) == 1 {
		if _, onlyNil := recv.tokens[domainTokenNil]; onlyNil {
			return domainTokenValue(domainTokenNil)
		}
	}
	return val
}

// transferSource transfers a Ctx call.
func (ctx *fixpointContext) transferSource(st *domainState, instr ssa.Instruction, plan transferCallPlan, mode transferCallMode) domainValue {
	e := ctx.e
	api := plan.api
	fresh := uint8(0)
	if len(plan.args) > 0 {
		fresh = plan.args[0].fresh
	}
	prov := domainSourceProv(api.Source, fresh)
	switch api.Recv {
	case zerologapi.TypeEvent:
		// Event.Ctx writes the objects its receiver may hold, in
		// place, and returns its receiver.
		strong := mode != transferModeGo && ctx.transferStrongProv(st, plan)
		for t := range plan.recv.tokens {
			if t < 0 {
				continue
			}
			if strong {
				// Disabled is kept: a disabled event that gets a
				// context still logs nothing.
				st.prov[t] = prov | (e.domainProvOf(st, t) & domainProvDisabled)
			} else {
				st.prov[t] = e.domainProvOf(st, t) | prov
			}
			ctx.writes.prov[t] = true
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

// transferStrongProv reports whether an Event.Ctx call may replace the
// provenance of its receiver's domainObject: the receiver holds exactly
// that one domainObject, no goroutine or escaping closure may write it,
// and a loop site has no other live reference.
func (ctx *fixpointContext) transferStrongProv(st *domainState, plan transferCallPlan) bool {
	if len(plan.recv.tokens) != 1 {
		return false
	}
	for t := range plan.recv.tokens {
		if t < 0 || st.concurrent[t] {
			return false
		}
		if ctx.e.objects[t].loop && ctx.transferOtherLiveReference(st, t, plan.recvVal) {
			return false
		}
	}
	return true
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
	_ = contextVal
	// The callback is a func value: apply each literal it may hold
	// with the Context as its argument, and havoc what an unknown
	// callback can reach, except the Logger's provenance.
	ran := false
	for t := range plan.args[0].tokens {
		if t >= 0 && e.objects[t].kind == domainObjectFunc {
			fn := e.objects[t].fn
			bindings := ctx.transferBindingsOf(st, t)
			if e.summaryJoinEntry(fn, st, []domainValue{contextVal}, bindings) {
				e.dirty = true
			}
			e.applySummary(st, fn)
			ran = true
		}
	}
	if !ran {
		ctx.transferEscapeFuncs(st, plan.args[0])
	}
}
