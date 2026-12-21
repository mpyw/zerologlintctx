// The transfer of a block: its entry state, Phis, edges, returns
// and deferred calls, the values of SSA values, and the dispatch
// table of instruction forms.
//
//declscope:namespace transfer
package abstract

import (
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"reflect"
	"sort"
	"strconv"
	"strings"

	"golang.org/x/tools/go/ssa"

	"github.com/mpyw/zerologlintctx/internal/abstract/domain"
	"github.com/mpyw/zerologlintctx/internal/zerologapi"
)

// transferSucc is the state on one successor edge of a block.
//
//declscope:shared // the transfer, driven by fixpoint
type transferSucc struct {
	block *ssa.BasicBlock
	state *domain.State
}

// transferBlock transfers one block from its entry state and
// returns the state on each successor edge, in successor index
// order. phiVals holds, per Phi of the block and predecessor
// position, the join of the operand values that edge has
// carried: a Phi reads no more of an edge state than its
// operand, so the edge states themselves are not kept, and
// the live states of a function are its block entries alone.
// The working state itself is handed to one successor:
// nothing reads it after the block, and cloning it for the
// edge only to join the clone into the successor's entry
// copies every map of the state per block transfer.
//
//declscope:shared // the transfer, driven by fixpoint
func (ctx *fixpointContext) transferBlock(in *domain.State, phis []*ssa.Phi, phiVals [][]domain.Value) []transferSucc {
	b := ctx.block
	st := in.Clone()
	// Prune values that are not live into the block.
	for _, v := range ctx.info.deadAtEntry[b.Index] {
		delete(st.Vals, v)
	}
	// Phis take the join of their edges.
	for i, phi := range phis {
		val := domain.BottomValue()
		for _, edgeVal := range phiVals[i] {
			val.JoinInto(edgeVal)
		}
		if ctx.e.KeepType(phi.Type()) {
			st.Vals[phi] = val
		}
	}
	var succs []transferSucc
	for _, instr := range b.Instrs {
		if _, isPhi := instr.(*ssa.Phi); isPhi {
			continue
		}
		// Prune values that are not live before the instruction,
		// so a dead reference does not count as keeping an domain.Object.
		for _, v := range ctx.info.deadBefore[instr] {
			delete(st.Vals, v)
		}
		switch instr := instr.(type) {
		case *ssa.Jump:
			succs = append(succs, transferSucc{b.Succs[0], st})
		case *ssa.If:
			// The second edge is cloned from the state as it
			// is, then the first edge takes the state itself,
			// refined in place. Both edges to one successor
			// keep the second, as a map keyed by successor
			// did.
			edge1 := ctx.transferIfEdge(st, instr, 1, false)
			edge0 := ctx.transferIfEdge(st, instr, 0, true)
			if b.Succs[0] == b.Succs[1] {
				if edge1 != nil {
					succs = append(succs, transferSucc{b.Succs[1], edge1})
				} else if edge0 != nil {
					succs = append(succs, transferSucc{b.Succs[0], edge0})
				}
				break
			}
			first, second := transferSucc{b.Succs[0], edge0}, transferSucc{b.Succs[1], edge1}
			if second.block.Index < first.block.Index {
				first, second = second, first
			}
			if first.state != nil {
				succs = append(succs, first)
			}
			if second.state != nil {
				succs = append(succs, second)
			}
		case *ssa.Return:
			ctx.transferReturn(st, instr)
		case *ssa.Panic:
			// Deferred calls at a panic point are not modeled:
			// they are applied at returns only.
		default:
			ctx.transferInstruction(st, instr)
		}
	}
	return succs
}

// transferIfEdge is the state on successor i of an If, or nil when no run
// takes that edge: a branch on a constant, refined by a nil check.
// take hands st itself to the edge, refined in place; the caller
// clones the other edge from st first.
func (ctx *fixpointContext) transferIfEdge(st *domain.State, instr *ssa.If, i int, take bool) *domain.State {
	if cond, ok := transferConstBool(ctx, st, instr.Cond); ok {
		if (i == 0) != cond {
			return nil
		}
		if take {
			return st
		}
		return st.Clone()
	}
	edge := st
	if !take {
		edge = st.Clone()
	}
	// Nil refinement: on the edge where v != nil holds, nil is
	// removed from what v may hold; where v == nil holds, v holds
	// only nil. That is #447. An unknown object may be nil — a
	// parameter error, a pointer a call returned — although its
	// value holds no nil token, so the edge where it is nil is
	// reachable however the tokens read; only a value of known
	// objects alone cannot be nil.
	if v, isNilCheck, negated := transferNilCheck(instr.Cond); isNilCheck {
		holds := (i == 0) != negated // v == nil holds on this edge
		if val, ok := edge.Vals[v]; ok {
			if holds {
				if len(val.Points.Tokens) > 0 && !ctx.transferMayBeNil(val) {
					return nil // v cannot be nil here
				}
				val.Points.Tokens = []domain.Token{domain.TokenNil}
			} else {
				val = val.WithoutToken(domain.TokenNil)
				if len(val.Points.Tokens) == 0 {
					return nil // v is nil on every run here
				}
			}
			edge.Vals[v] = val
		}
	}
	return edge
}

// transferMayBeNil reports whether val may hold nil: a nil or
// unknown token, or an unknown object, whose concrete value the
// caller or an unseen call chose and may have chosen nil. A known
// object — an allocation site, a func literal, a global's address
// — is never nil.
func (ctx *fixpointContext) transferMayBeNil(val domain.Value) bool {
	for _, t := range val.Points.Tokens {
		if t < 0 || ctx.e.Objects[t].Unknown {
			return true
		}
	}
	return false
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
func transferConstBool(ctx *fixpointContext, st *domain.State, cond ssa.Value) (bool, bool) {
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
		if val, ok := st.Vals[cond]; ok && val.Constant != nil {
			return val.Constant.Str == "true", true
		}
	}
	return false, false
}

// transferFilteredState is st kept to what roots reach: the cells
// and provenances of reachable objects, the weak layer shared,
// and no values or deferred calls. A creation state, a deferred
// registration and a go check are kept in this form, so keeping
// one does not clone the whole state of its function.
func (ctx *fixpointContext) transferFilteredState(st *domain.State, roots []domain.Value) *domain.State {
	e := ctx.e
	reachable := e.transferReachableObjects(st, roots, false, true, nil)
	out := domain.NewState()
	out.Cells = make(map[domain.Cell]domain.Value, len(reachable)*2)
	out.Prov = make(map[int]domain.Prov, len(reachable))
	out.Concurrent = make(map[int]bool, len(reachable))
	out.MustCells = make(map[string]domain.MustCell, len(st.MustCells))
	out.MustProv = make(map[string]domain.Prov, len(st.MustProv))
	out.MustAlias = make(map[string]domain.MustAlias, len(st.MustAlias))
	for obj := range reachable {
		for _, cell := range e.cellsByObj[obj] {
			if val, ok := st.Cells[cell]; ok {
				out.Cells[cell] = val
			}
		}
		if prov, ok := st.Prov[obj]; ok {
			out.Prov[obj] = prov
		}
		if st.Concurrent[obj] {
			out.Concurrent[obj] = true
		}
	}
	for key, fact := range st.MustCells {
		keep := true
		for _, cell := range fact.Cells {
			if !reachable[cell.Obj] {
				keep = false
			}
		}
		if keep {
			out.MustCells[key] = fact
		}
	}
	for key := range st.MustProv {
		keep := true
		for _, t := range domain.MustTokens(key) {
			if t >= 0 && !reachable[int(t)] {
				keep = false
			}
		}
		if keep {
			out.MustProv[key] = st.MustProv[key]
		}
	}
	for key, alias := range st.MustAlias {
		out.MustAlias[key] = alias
	}
	out.ShareWeakLayer(st)
	return out
}

// transferCreationState is the state a closure creation keeps:
// its binding cells and what they reach.
func (ctx *fixpointContext) transferCreationState(st *domain.State, obj int) *domain.State {
	bindings := ctx.transferBindingsOf(st, obj)
	out := ctx.transferFilteredState(st, bindings)
	fn := ctx.e.Objects[obj].Fn
	if fn != nil {
		for i := range fn.FreeVars {
			cell := domain.Cell{Obj: obj, Path: "bind" + strconv.Itoa(i)}
			if val, ok := st.Cells[cell]; ok {
				out.Cells[cell] = val
				ctx.e.registerCell(cell)
			}
		}
	}
	return out
}

// transferReturn applies the deferred calls registered in st, in
// reverse order of their defer statements, and records the return.
func (ctx *fixpointContext) transferReturn(st *domain.State, instr *ssa.Return) {
	ctx.transferApplyDeferred(st)
	ctx.transferJoinEscapedAtReturn(st)
	// The return state is kept to the cells this function has
	// written, the provenances, and the weak layer shared: its
	// summary exit and the global state read no more, and a go
	// verdict at the return reloads its receiver from a cell the
	// function wrote or from the entry state it still holds in
	// the block states. Values and deferred calls are dropped.
	retState := domain.NewState()
	retState.Cells = make(map[domain.Cell]domain.Value, len(ctx.e.writtenCells[ctx.fn])+16)
	retState.Prov = make(map[int]domain.Prov, len(st.Prov))
	retState.Concurrent = make(map[int]bool, len(st.Concurrent))
	for cell := range ctx.e.writtenCells[ctx.fn] {
		if val, ok := st.Cells[cell]; ok {
			retState.Cells[cell] = val
		}
	}
	for cell, val := range st.Cells {
		if ctx.e.Objects[cell.Obj].Global {
			retState.Cells[cell] = val
		}
	}
	for _, check := range ctx.goChecks {
		roots := []domain.Value{check.plan.recv, check.plan.recvAddr}
		roots = append(roots, check.plan.args...)
		for obj := range ctx.e.transferReachableObjects(st, roots, false, true, nil) {
			for _, cell := range ctx.e.cellsByObj[obj] {
				if val, ok := st.Cells[cell]; ok {
					retState.Cells[cell] = val
				}
			}
		}
	}
	for obj, prov := range st.Prov {
		retState.Prov[obj] = prov
	}
	for obj := range st.Concurrent {
		retState.Concurrent[obj] = true
	}
	// The must-write layer is shared, as the weak layer is: a
	// write to it copies first, so the escape handling below
	// does not reach the return state's facts. The provenances
	// and concurrent objects are copied, because that handling
	// writes them in st after the snapshot.
	retState.MustCells, retState.MustProv, retState.MustAlias = st.MustCells, st.MustProv, st.MustAlias
	retState.MustID, retState.MustShared = st.MustID, true
	st.MustShared = true
	retState.ShareWeakLayer(st)
	ctx.returnStates = append(ctx.returnStates, retState)
	if len(instr.Results) > 0 {
		var ret domain.Value
		if len(instr.Results) == 1 {
			ret = ctx.transferValue(st, instr.Results[0])
		} else {
			ret = domain.Value{Fields: make(map[int]*domain.Value)}
			for i, result := range instr.Results {
				f := ctx.transferValue(st, result)
				ret.Fields[i] = &f
			}
		}
		if ctx.hasRet {
			joined := ctx.ret.Clone()
			joined.JoinInto(ret)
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
func (ctx *fixpointContext) transferJoinEscapedAtReturn(st *domain.State) {
	e := ctx.e
	for obj := range e.escaped {
		_, ok := e.closureCreations[obj]
		if !ok {
			continue
		}
		// Only literals made in this function.
		if e.Objects[obj].SiteFn != ctx.fn {
			continue
		}
		fn := e.Objects[obj].Fn
		if fn == nil {
			continue
		}
		bindings := ctx.transferBindingsOf(st, obj)
		entry := e.entries[fn]
		if entry == nil || entry.Bottom {
			args := make([]domain.Value, len(fn.Params))
			for i, param := range fn.Params {
				args[i] = e.UnknownOriginValue(param.Type(), fmt.Sprintf("param:%p", param), true, fn)
			}
			if e.summaryJoinEntry(fn, st, args, bindings) {
				e.dirty = true
			}
			continue
		}
		// Join cells/prov/concurrent and bindings, keeping the
		// parameters the call gave it.
		params := make([]domain.Value, len(fn.Params))
		for i, param := range fn.Params {
			if val, ok := entry.Vals[param]; ok {
				params[i] = val.Clone()
			} else {
				params[i] = e.UnknownOriginValue(param.Type(), fmt.Sprintf("param:%p", param), true, fn)
			}
		}
		if e.summaryJoinEntry(fn, st, params, bindings) {
			e.dirty = true
		}
	}
}

// transferApplyDeferred applies every deferred call registered in st.
func (ctx *fixpointContext) transferApplyDeferred(st *domain.State) {
	if len(st.Deferred) == 0 {
		return
	}
	type registration struct {
		instr  ssa.Instruction
		action *deferredSummaryAction
	}
	actions := make([]registration, 0, len(st.Deferred))
	for instr, d := range st.Deferred {
		actions = append(actions, registration{instr, d.(*deferredSummaryAction)})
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
//
//declscope:shared // read by fixpoint for Phi edge operands
func (ctx *fixpointContext) transferValue(st *domain.State, v ssa.Value) domain.Value {
	if v == nil {
		return domain.Value{}
	}
	if val, ok := st.Vals[v]; ok {
		return val.Clone()
	}
	switch v := v.(type) {
	case *ssa.Const:
		return transferConstValue(v)
	case *ssa.Global:
		return domain.ObjectValue(ctx.e.GlobalObj(v))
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
				cur.JoinInto(&ctx.e.ObjectTable, creation, true)
			} else {
				ctx.e.closureCreations[obj] = creation
			}
		}
		return domain.ObjectValue(obj)
	case *ssa.Builtin:
		return domain.TokenValue(domain.TokenUnknown)
	}
	return ctx.transferUnknownOfValue(v)
}

// transferValueOf is the abstract value of v in st, recomputed
// through a load or a field address when v itself is no longer
// live in st: the address a load read is not kept live by the
// load, but the cell it read is what a strong update asks about.
func (ctx *fixpointContext) transferValueOf(st *domain.State, v ssa.Value) domain.Value {
	if val, ok := st.Vals[v]; ok {
		return val
	}
	switch v := v.(type) {
	case *ssa.UnOp:
		if v.Op == token.MUL {
			return ctx.transferLoad(st, ctx.transferValueOf(st, v.X), v.X, v.Type())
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
func (ctx *fixpointContext) transferUnknownOfValue(v ssa.Value) domain.Value {
	switch v.(type) {
	case *ssa.Parameter, *ssa.FreeVar:
		return ctx.e.UnknownOriginValue(v.Type(), fmt.Sprintf("param:%p", v), true, v.Parent())
	}
	single := true
	if instr, isInstr := v.(ssa.Instruction); isInstr && instr.Block() != nil &&
		ctx.info != nil && instr.Parent() == ctx.fn {
		single = !ctx.info.loopBlock[instr.Block().Index]
	}
	return ctx.e.UnknownOriginValue(v.Type(), fmt.Sprintf("value:%p", v), single, v.Parent())
}

// transferUnknownResult is the unknown result of a call the
// analysis cannot see, from the origin that call is: one instance
// outside a loop, a summary of the iterations inside one. A nil
// instruction, a deferred call applied at a return with no site,
// gives the generic unknown object of the type.
func (ctx *fixpointContext) transferUnknownResult(instr ssa.Instruction, typ types.Type) domain.Value {
	if typ == nil {
		return domain.Value{}
	}
	if instr == nil {
		instr = ctx.deferredInstr
	}
	if instr == nil {
		return ctx.e.UnknownValue(typ)
	}
	return ctx.e.UnknownOriginValue(typ, fmt.Sprintf("call:%p", instr),
		!ctx.transferLoopSite(instr), instr.Parent())
}

// transferRetypeValue is val read as a value of type typ, after a
// conversion or a type assertion. A token whose object is of typ,
// or of a type assignable to typ as an event is to an interface it
// implements, or of a type with the same underlying type as typ
// (a defined Logger converted back to Logger is the same value),
// keeps its object. Any other token — an interface origin
// asserted to a pointer type, a pointer converted to a type of
// a different underlying — is replaced by the unknown
// object of this instruction and typ, so may-alias is only ever
// between objects of one type and a weak write is never keyed by a
// type the object is not of.
func (ctx *fixpointContext) transferRetypeValue(instr ssa.Instruction, val domain.Value, typ types.Type) domain.Value {
	if len(val.Points.Tokens) == 0 {
		// A value of an irrelevant type holds no token, but
		// boxed in an interface it is a value the nil check
		// reads: an error returned as a concrete pointer on
		// one path and nil on another joined to nil alone,
		// and the error branch was unreachable. Read as a
		// relevant nil-able type, it is unknown.
		if !val.IsBottom() && len(val.Fields) == 0 && ctx.e.RelevantType(typ) {
			switch typ.Underlying().(type) {
			case *types.Interface, *types.Pointer, *types.Slice,
				*types.Map, *types.Chan, *types.Signature:
				return ctx.transferUnknownResult(instr, typ)
			}
		}
		return val
	}
	if domain.IsComposite(typ) {
		return val
	}
	out := domain.Value{Fresh: val.Fresh, Fields: val.Fields}
	for _, t := range val.Points.Tokens {
		switch {
		case t == domain.TokenNil:
			out.AddToken(t)
		case t == domain.TokenUnknown:
			out.JoinInto(ctx.transferUnknownResult(instr, typ))
		case types.Identical(ctx.e.Objects[t].Typ, typ) ||
			types.AssignableTo(ctx.e.Objects[t].Typ, typ) ||
			types.Identical(ctx.e.Objects[t].Typ.Underlying(), typ.Underlying()):
			out.AddToken(t)
		default:
			out.JoinInto(ctx.transferUnknownResult(instr, typ))
		}
	}
	return out
}

// transferMustIdentity names the choice a value holds, for the
// guard of a must-write fact: the derivation of the value,
// normalized through the operations that keep the same
// concrete value — a chain call returning its receiver, a
// conversion, a field or tuple extraction, a load or field
// address of a place. The two derivations of one place hold
// one identity: the field extracted from a loaded struct and
// the load of that field's address are the same choice, as
// are an element of a loaded array and the load of its
// address, so a store through a Phi pointer put in a field is
// the write the load back through the field reads. An
// address identity ends in &, and the load of it is the place
// identity without it. Two values with one identity are the
// same choice on every run that reaches both; two receives,
// two calls and two Phis are different choices however alike
// their token sets are.
func (ctx *fixpointContext) transferMustIdentity(v ssa.Value) string {
	if v == nil {
		return ""
	}
	if identity, ok := ctx.e.identityCache[v]; ok {
		return identity
	}
	identity := ctx.transferMustIdentitySeen(v, make(map[ssa.Value]bool))
	ctx.e.identityCache[v] = identity
	return identity
}

func (ctx *fixpointContext) transferMustIdentitySeen(v ssa.Value, seen map[ssa.Value]bool) (identity string) {
	if v == nil || seen[v] {
		return ""
	}
	if identity, ok := ctx.e.identityCache[v]; ok {
		return identity
	}
	if free, isFree := v.(*ssa.FreeVar); isFree {
		if identity, ok := ctx.e.bindingIdentities[free]; ok {
			return identity
		}
	}
	seen[v] = true
	defer func() {
		delete(seen, v)
		if identity != "" {
			ctx.e.identityCache[v] = identity
		}
	}()
	switch v := v.(type) {
	case *ssa.Phi:
		// A Phi whose edges all hold one choice is that
		// choice: a variable reassigned a chain on itself
		// in a branch is still the event it was.
		for _, edge := range v.Edges {
			edgeIdentity := ctx.transferMustIdentitySeen(edge, seen)
			if edgeIdentity == "" {
				continue
			}
			if identity == "" {
				identity = edgeIdentity
			} else if identity != edgeIdentity {
				return fmt.Sprintf("%p", v)
			}
		}
		if identity != "" {
			return identity
		}
	case nil:
		return ""
	case *ssa.Call:
		if fn := v.Call.StaticCallee(); fn != nil && len(v.Call.Args) > 0 {
			if tf, isFunc := fn.Object().(*types.Func); isFunc &&
				zerologapi.Classify(tf).SameAsRecv {
				return ctx.transferMustIdentitySeen(v.Call.Args[0], seen)
			}
		}
	case *ssa.Convert:
		return ctx.transferMustIdentitySeen(v.X, seen)
	case *ssa.ChangeType:
		return ctx.transferMustIdentitySeen(v.X, seen)
	case *ssa.ChangeInterface:
		return ctx.transferMustIdentitySeen(v.X, seen)
	case *ssa.MakeInterface:
		return ctx.transferMustIdentitySeen(v.X, seen)
	case *ssa.TypeAssert:
		return ctx.transferMustIdentitySeen(v.X, seen)
	case *ssa.Field:
		if base := ctx.transferMustIdentitySeen(v.X, seen); base != "" {
			return base + "." + strconv.Itoa(v.Field)
		}
	case *ssa.Index:
		if base := ctx.transferMustIdentitySeen(v.X, seen); base != "" {
			return base + "[" + ctx.transferMustIdentity(v.Index) + "]"
		}
	case *ssa.Extract:
		return ctx.transferMustIdentitySeen(v.Tuple, seen) + "." + strconv.Itoa(v.Index)
	case *ssa.UnOp:
		if v.Op == token.MUL {
			if base := ctx.transferMustIdentitySeen(v.X, seen); base != "" {
				return transferMustLoadIdentity(base)
			}
		}
	case *ssa.FieldAddr:
		if base := ctx.transferMustIdentitySeen(v.X, seen); base != "" {
			return transferMustAddrIdentity(base, "."+strconv.Itoa(v.Field))
		}
	case *ssa.IndexAddr:
		if base := ctx.transferMustIdentitySeen(v.X, seen); base != "" {
			return transferMustAddrIdentity(base, "["+ctx.transferMustIdentity(v.Index)+"]")
		}
	case *ssa.Slice:
		return ctx.transferMustIdentitySeen(v.X, seen) + "[:]"
	}
	return fmt.Sprintf("%p", v)
}

// transferMustAddrIdentity is the identity of the address of
// the place step selects from the value base names: a field
// or element of the struct or array base points to, or, where
// base is itself the address of a place, of that place. The
// load of the address is the place identity the extraction
// of the same field or element from the loaded value holds.
func transferMustAddrIdentity(base, step string) string {
	if strings.HasSuffix(base, "&") {
		return strings.TrimSuffix(base, "&") + step + "&"
	}
	return base + "*" + step + "&"
}

// transferMustLoadIdentity is the identity of the value a
// load of the address identity names holds: the place itself
// where the address is a field or element address, and one
// dereference past the pointer otherwise.
func transferMustLoadIdentity(identity string) string {
	if strings.HasSuffix(identity, "&") {
		return strings.TrimSuffix(identity, "&")
	}
	return identity + "*"
}

// transferWriteProv writes prov to the provenance of obj in st:
// replaced where replace holds, joined otherwise, and weak-written
// into the may-alias objects of its type either way, by obj as
// writer. Making an object is not a write and does not go through
// here.
func (ctx *fixpointContext) transferWriteProv(st *domain.State, obj int, prov domain.Prov, replace bool) {
	if zerologapi.TypeOf(ctx.e.Objects[obj].Typ) == zerologapi.TypeNone {
		// Provenance is a zerolog object's state; a write to
		// any other object is havoc of its cells, not of a
		// provenance nothing reads.
		return
	}
	if replace {
		st.Prov[obj] = prov
	} else {
		st.Prov[obj] = ctx.e.OwnProvOf(st, obj) | prov
	}
	ctx.e.DropMustProv(st, []int{obj}, "")
	st.WeakProvWrite(ctx.e.Objects[obj].TypeKey, obj, prov)
	ctx.writes.recordProv(obj)
	ctx.writes.recordWeakProv(ctx.e.Objects[obj].TypeKey, obj)
}

// transferConstValue is the abstract value of a constant.
func transferConstValue(c *ssa.Const) domain.Value {
	if c.Value == nil {
		v := domain.TokenValue(domain.TokenNil)
		if zerologapi.IsContextType(c.Type()) {
			v.Fresh = domain.OtherOnly
		}
		return v
	}
	v := domain.Value{Constant: &domain.Const{Str: c.Value.String()}}
	if c.Value.Kind() == constant.Int {
		if n, ok := constant.Int64Val(c.Value); ok {
			v.Constant.Num = n
		} else {
			v.Constant = nil
		}
	}
	if c.Value.Kind() == constant.Bool {
		v.Constant.Str = strconv.FormatBool(constant.BoolVal(c.Value))
	}
	return v
}

// transferSetResult records the result of instr in st.
func (ctx *fixpointContext) transferSetResult(st *domain.State, instr ssa.Instruction, val domain.Value) {
	if v, isValue := instr.(ssa.Value); isValue && ctx.e.KeepType(v.Type()) {
		st.Vals[v] = val
	}
}

// transferLoopSite reports whether instr is in a loop of its function.
func (ctx *fixpointContext) transferLoopSite(instr ssa.Instruction) bool {
	if ctx.info == nil || ctx.block == nil {
		return true
	}
	return ctx.info.loopBlock[ctx.block.Index]
}

// transferHandler transfers one instruction form.
type transferHandler func(ctx *fixpointContext, st *domain.State, instr ssa.Instruction)

// transferTyped registers h for instructions of type T in table.
func transferTyped[T ssa.Instruction](table map[reflect.Type]transferHandler,
	h func(ctx *fixpointContext, st *domain.State, instr T)) {
	var zero T
	table[reflect.TypeOf(zero)] = func(ctx *fixpointContext, st *domain.State, instr ssa.Instruction) {
		h(ctx, st, instr.(T))
	}
}

// transferDispatch is the dispatch table of instruction forms, by
// family: memory and container forms in transfer_memory.go, calls
// in transfer_call.go. A form with no handler is an unknown value.
var transferDispatch = func() map[reflect.Type]transferHandler {
	table := make(map[reflect.Type]transferHandler)
	transferTyped(table, (*fixpointContext).transferAlloc)
	transferTyped(table, (*fixpointContext).transferMakeSlice)
	transferTyped(table, (*fixpointContext).transferMakeMap)
	transferTyped(table, (*fixpointContext).transferMakeChan)
	transferTyped(table, (*fixpointContext).transferMakeClosure)
	transferTyped(table, (*fixpointContext).transferConvert)
	transferTyped(table, (*fixpointContext).transferChangeInterface)
	transferTyped(table, (*fixpointContext).transferChangeType)
	transferTyped(table, (*fixpointContext).transferMakeInterface)
	transferTyped(table, (*fixpointContext).transferMultiConvert)
	transferTyped(table, (*fixpointContext).transferSliceToArrayPointer)
	transferTyped(table, (*fixpointContext).transferTypeAssert)
	transferTyped(table, (*fixpointContext).transferExtract)
	transferTyped(table, (*fixpointContext).transferField)
	transferTyped(table, (*fixpointContext).transferFieldAddrInstr)
	transferTyped(table, (*fixpointContext).transferIndexAddr)
	transferTyped(table, (*fixpointContext).transferIndex)
	transferTyped(table, (*fixpointContext).transferLookup)
	transferTyped(table, func(ctx *fixpointContext, st *domain.State, instr *ssa.Slice) {
		ctx.transferSetResult(st, instr, ctx.transferSlice(st, instr))
	})
	transferTyped(table, func(ctx *fixpointContext, st *domain.State, instr *ssa.Range) {
		ctx.transferSetResult(st, instr, ctx.transferValue(st, instr.X))
	})
	transferTyped(table, (*fixpointContext).transferNext)
	transferTyped(table, (*fixpointContext).transferSelect)
	transferTyped(table, func(ctx *fixpointContext, st *domain.State, instr *ssa.Send) {
		ctx.transferStoreElem(st, ctx.transferValue(st, instr.Chan),
			ctx.transferValue(st, instr.X), instr.X.Type())
	})
	transferTyped(table, func(ctx *fixpointContext, st *domain.State, instr *ssa.Store) {
		ctx.transferStore(st, ctx.transferValue(st, instr.Addr), instr.Addr,
			ctx.transferValue(st, instr.Val), instr.Val, instr.Val.Type())
	})
	transferTyped(table, func(ctx *fixpointContext, st *domain.State, instr *ssa.MapUpdate) {
		ctx.transferStoreElem(st, ctx.transferValue(st, instr.Map),
			ctx.transferValue(st, instr.Value), instr.Value.Type())
	})
	transferTyped(table, func(ctx *fixpointContext, st *domain.State, instr *ssa.BinOp) {
		ctx.transferSetResult(st, instr, ctx.transferBinOp(st, instr))
	})
	transferTyped(table, func(ctx *fixpointContext, st *domain.State, instr *ssa.UnOp) {
		ctx.transferSetResult(st, instr, ctx.transferUnOp(st, instr))
	})
	transferTyped(table, func(ctx *fixpointContext, st *domain.State, instr *ssa.Call) {
		ctx.transferSetResult(st, instr, ctx.transferCall(st, instr, &instr.Call, transferModeCall))
	})
	transferTyped(table, func(ctx *fixpointContext, st *domain.State, instr *ssa.Go) {
		ctx.transferCall(st, instr, &instr.Call, transferModeGo)
	})
	transferTyped(table, func(ctx *fixpointContext, st *domain.State, instr *ssa.Defer) {
		ctx.transferRegisterDeferred(st, instr, &instr.Call)
	})
	transferTyped(table, func(ctx *fixpointContext, st *domain.State, instr *ssa.RunDefers) {
		ctx.transferApplyDeferred(st)
	})
	transferTyped(table, func(ctx *fixpointContext, st *domain.State, instr *ssa.DebugRef) {})
	return table
}()

// transferInstruction transfers one instruction that is not a
// terminator, by the dispatch table.
func (ctx *fixpointContext) transferInstruction(st *domain.State, instr ssa.Instruction) {
	if handler, ok := transferDispatch[reflect.TypeOf(instr)]; ok {
		handler(ctx, st, instr)
		return
	}
	if v, isValue := instr.(ssa.Value); isValue {
		ctx.transferSetResult(st, instr, ctx.transferUnknownOfValue(v))
	}
}
