// The transfer of memory and container instructions: allocations,
// conversions, loads and stores, cells, weak writes, addresses,
// reachability and the strong-update predicate.
//
//declscope:namespace transfer
package abstract

import (
	"go/token"
	"go/types"
	"strconv"

	"golang.org/x/tools/go/ssa"

	"github.com/mpyw/zerologlintctx/internal/abstract/domain"
	"github.com/mpyw/zerologlintctx/internal/zerologapi"
)

// transferAlloc transfers a local variable allocation.
func (ctx *fixpointContext) transferAlloc(st *domain.State, instr *ssa.Alloc) {
	e := ctx.e
	elem := instr.Type().Underlying().(*types.Pointer).Elem()
	if !e.KeepType(elem) {
		ctx.transferSetResult(st, instr, domain.Value{})
		return
	}
	obj := e.SiteObj(instr, domain.ObjectCell, instr.Type(), ctx.transferLoopSite(instr))
	ctx.transferInitCell(st, domain.Cell{Obj: obj}, elem, obj)
	ctx.transferSetResult(st, instr, domain.ObjectValue(obj))
}

// transferMakeSlice transfers a slice allocation.
func (ctx *fixpointContext) transferMakeSlice(st *domain.State, instr *ssa.MakeSlice) {
	ctx.transferMakeContainer(st, instr, instr.Type().Underlying().(*types.Slice).Elem())
}

// transferMakeMap transfers a map allocation.
func (ctx *fixpointContext) transferMakeMap(st *domain.State, instr *ssa.MakeMap) {
	ctx.transferMakeContainer(st, instr, instr.Type().Underlying().(*types.Map).Elem())
}

// transferMakeChan transfers a channel allocation.
func (ctx *fixpointContext) transferMakeChan(st *domain.State, instr *ssa.MakeChan) {
	ctx.transferMakeContainer(st, instr, instr.Type().Underlying().(*types.Chan).Elem())
}

// transferMakeContainer transfers a slice, map or channel
// allocation: one object with a summary element cell.
func (ctx *fixpointContext) transferMakeContainer(st *domain.State, instr ssa.Instruction, elem types.Type) {
	e := ctx.e
	result := instr.(ssa.Value)
	if !e.RelevantType(result.Type()) {
		ctx.transferSetResult(st, instr, domain.Value{})
		return
	}
	obj := e.SiteObj(instr, domain.ObjectCell, result.Type(), ctx.transferLoopSite(instr))
	ctx.transferInitCell(st, domain.Cell{Obj: obj, Path: "*"}, elem, -1)
	ctx.transferSetResult(st, instr, domain.ObjectValue(obj))
}

// transferConvert transfers a conversion: the value retyped.
func (ctx *fixpointContext) transferConvert(st *domain.State, instr *ssa.Convert) {
	ctx.transferConversion(st, instr)
}

// transferChangeInterface transfers an interface conversion.
func (ctx *fixpointContext) transferChangeInterface(st *domain.State, instr *ssa.ChangeInterface) {
	ctx.transferConversion(st, instr)
}

// transferChangeType transfers a named-type conversion.
func (ctx *fixpointContext) transferChangeType(st *domain.State, instr *ssa.ChangeType) {
	ctx.transferConversion(st, instr)
}

// transferMakeInterface transfers boxing a value in an interface.
func (ctx *fixpointContext) transferMakeInterface(st *domain.State, instr *ssa.MakeInterface) {
	ctx.transferConversion(st, instr)
}

// transferMultiConvert transfers a multi-value conversion.
func (ctx *fixpointContext) transferMultiConvert(st *domain.State, instr *ssa.MultiConvert) {
	ctx.transferConversion(st, instr)
}

// transferSliceToArrayPointer transfers a slice-to-array conversion.
func (ctx *fixpointContext) transferSliceToArrayPointer(st *domain.State, instr *ssa.SliceToArrayPointer) {
	ctx.transferConversion(st, instr)
}

// transferConversion is the value of a conversion instruction: its
// operand, retyped to the result type.
func (ctx *fixpointContext) transferConversion(st *domain.State, instr ssa.Instruction) {
	x := instr.Operands(nil)[0]
	val := ctx.transferValue(st, *x)
	if v, isValue := instr.(ssa.Value); isValue {
		val = ctx.e.RetypeValue(val, v.Type(), func() domain.Value { return ctx.transferUnknownResult(instr, v.Type()) })
		if zerologapi.IsContextType(v.Type()) && val.Fresh == 0 {
			val.Fresh = domain.OtherOnly
		}
	}
	ctx.transferSetResult(st, instr, val)
}

// transferTypeAssert transfers a type assertion: the asserted
// value retyped, in a tuple with the ok flag only in the
// comma-ok form; the single-value form is the value itself.
func (ctx *fixpointContext) transferTypeAssert(st *domain.State, instr *ssa.TypeAssert) {
	x := ctx.transferValue(st, instr.X)
	if !instr.CommaOk {
		ctx.transferSetResult(st, instr,
			ctx.e.RetypeValue(x, instr.Type(), func() domain.Value { return ctx.transferUnknownResult(instr, instr.Type()) }))
		return
	}
	val := domain.Value{Fields: map[int]*domain.Value{}}
	asserted := instr.Type().Underlying().(*types.Tuple).At(0).Type()
	x = ctx.e.RetypeValue(x, asserted, func() domain.Value { return ctx.transferUnknownResult(instr, asserted) })
	val.Fields[0] = &x
	ok := domain.Value{}
	val.Fields[1] = &ok
	ctx.transferSetResult(st, instr, val)
}

// transferExtract transfers taking one result of a tuple.
func (ctx *fixpointContext) transferExtract(st *domain.State, instr *ssa.Extract) {
	tuple := ctx.transferValue(st, instr.Tuple)
	if f, ok := tuple.Fields[instr.Index]; ok {
		ctx.transferSetResult(st, instr, f.Clone())
	} else {
		ctx.transferSetResult(st, instr, ctx.transferUnknownOfValue(instr))
	}
}

// transferField transfers reading a field of a struct value.
func (ctx *fixpointContext) transferField(st *domain.State, instr *ssa.Field) {
	x := ctx.transferValue(st, instr.X)
	if f, ok := x.Fields[instr.Field]; ok {
		ctx.transferSetResult(st, instr, f.Clone())
	} else {
		ctx.transferSetResult(st, instr, ctx.transferUnknownOfValue(instr))
	}
}

// transferFieldAddrInstr transfers taking a field's address.
func (ctx *fixpointContext) transferFieldAddrInstr(st *domain.State, instr *ssa.FieldAddr) {
	ctx.transferSetResult(st, instr, ctx.transferFieldAddr(st,
		ctx.transferValue(st, instr.X), instr.X.Type(), instr.Field, instr.Type()))
}

// transferIndexAddr transfers taking an element's address.
func (ctx *fixpointContext) transferIndexAddr(st *domain.State, instr *ssa.IndexAddr) {
	index := ctx.transferIndexPath(st, instr.Index)
	ctx.transferSetResult(st, instr, ctx.transferElemAddr(st,
		ctx.transferValue(st, instr.X), instr.X.Type(), index, instr.Type()))
}

// transferIndex transfers reading an array element.
func (ctx *fixpointContext) transferIndex(st *domain.State, instr *ssa.Index) {
	x := ctx.transferValue(st, instr.X)
	if idx, ok := ctx.transferConstIndex(st, instr.Index); ok {
		if f, has := x.Fields[idx]; has {
			ctx.transferSetResult(st, instr, f.Clone())
			return
		}
	}
	val := domain.BottomValue()
	for _, f := range x.Fields {
		val.JoinInto(*f)
	}
	if len(x.Fields) == 0 {
		val = ctx.transferUnknownOfValue(instr)
	}
	ctx.transferSetResult(st, instr, val)
}

// transferLookup transfers a map lookup or string index.
func (ctx *fixpointContext) transferLookup(st *domain.State, instr *ssa.Lookup) {
	x := ctx.transferValue(st, instr.X)
	elem := instr.Type()
	if instr.CommaOk {
		elem = instr.Type().Underlying().(*types.Tuple).At(0).Type()
	}
	val := ctx.transferLoadElem(st, x, elem)
	if instr.CommaOk {
		tuple := domain.Value{Fields: map[int]*domain.Value{0: &val, 1: {}}}
		ctx.transferSetResult(st, instr, tuple)
	} else {
		ctx.transferSetResult(st, instr, val)
	}
}

// transferNext transfers a range iteration step.
func (ctx *fixpointContext) transferNext(st *domain.State, instr *ssa.Next) {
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
	val := domain.Value{Fields: map[int]*domain.Value{}}
	ok := domain.Value{}
	val.Fields[0] = &ok
	key := domain.Value{}
	val.Fields[1] = &key
	if elem != nil {
		elemVal := ctx.transferLoadElem(st, iter, elem)
		// A range over a slice or array also sees the elements of
		// the value itself.
		for _, f := range iter.Fields {
			elemVal.JoinInto(*f)
		}
		val.Fields[2] = &elemVal
	} else {
		unknown := e.UnknownValue(nil)
		val.Fields[2] = &unknown
	}
	ctx.transferSetResult(st, instr, val)
}

// transferSelect transfers a select: each receive loads its
// channel's element cell, each send stores to it.
func (ctx *fixpointContext) transferSelect(st *domain.State, instr *ssa.Select) {
	val := domain.Value{Fields: map[int]*domain.Value{}}
	index := domain.Value{}
	val.Fields[0] = &index
	field := 1
	for _, state := range instr.States {
		chanVal := ctx.transferValue(st, state.Chan)
		if state.Dir == types.SendOnly {
			ctx.transferStoreElem(st, chanVal, ctx.transferValue(st, state.Send), state.Send.Type())
		} else {
			elem := state.Chan.Type().Underlying().(*types.Chan).Elem()
			recv := ctx.transferLoadElem(st, chanVal, elem)
			val.Fields[field] = &recv
			field++
		}
	}
	ctx.transferSetResult(st, instr, val)
}

// transferBinOp is the abstract value of a binary operation: a constant
// when both operands are, and otherwise nothing the domain keeps,
// except a pointer difference or unsafe arithmetic, which is
// unknown.
func (ctx *fixpointContext) transferBinOp(st *domain.State, instr *ssa.BinOp) domain.Value {
	x := ctx.transferValue(st, instr.X)
	y := ctx.transferValue(st, instr.Y)
	if x.Constant != nil && y.Constant != nil {
		switch instr.Op {
		case token.ADD, token.SUB, token.MUL, token.QUO, token.REM,
			token.AND, token.OR, token.XOR, token.SHL, token.SHR, token.AND_NOT:
			var n int64
			switch instr.Op {
			case token.ADD:
				n = x.Constant.Num + y.Constant.Num
			case token.SUB:
				n = x.Constant.Num - y.Constant.Num
			case token.MUL:
				n = x.Constant.Num * y.Constant.Num
			case token.QUO:
				if y.Constant.Num == 0 {
					return domain.Value{}
				}
				n = x.Constant.Num / y.Constant.Num
			case token.REM:
				if y.Constant.Num == 0 {
					return domain.Value{}
				}
				n = x.Constant.Num % y.Constant.Num
			case token.AND:
				n = x.Constant.Num & y.Constant.Num
			case token.OR:
				n = x.Constant.Num | y.Constant.Num
			case token.XOR:
				n = x.Constant.Num ^ y.Constant.Num
			case token.SHL:
				n = x.Constant.Num << y.Constant.Num
			case token.SHR:
				n = x.Constant.Num >> y.Constant.Num
			case token.AND_NOT:
				n = x.Constant.Num &^ y.Constant.Num
			}
			return domain.Value{Constant: &domain.Const{Str: strconv.FormatInt(n, 10), Num: n}}
		case token.EQL, token.NEQ, token.LSS, token.LEQ, token.GTR, token.GEQ:
			var holds bool
			switch instr.Op {
			case token.EQL:
				holds = x.Constant.Str == y.Constant.Str
			case token.NEQ:
				holds = x.Constant.Str != y.Constant.Str
			case token.LSS:
				holds = x.Constant.Num < y.Constant.Num
			case token.LEQ:
				holds = x.Constant.Num <= y.Constant.Num
			case token.GTR:
				holds = x.Constant.Num > y.Constant.Num
			case token.GEQ:
				holds = x.Constant.Num >= y.Constant.Num
			}
			return domain.Value{Constant: &domain.Const{Str: strconv.FormatBool(holds)}}
		}
	}
	if _, isPtr := instr.Type().Underlying().(*types.Pointer); isPtr {
		return ctx.transferUnknownOfValue(instr)
	}
	return domain.Value{}
}

// transferUnOp is the abstract value of a unary operation: a load, a
// receive, or a constant operation.
func (ctx *fixpointContext) transferUnOp(st *domain.State, instr *ssa.UnOp) domain.Value {
	switch instr.Op {
	case token.MUL: // *x, a load
		return ctx.transferLoad(st, ctx.transferValue(st, instr.X), instr.X, instr.Type())
	case token.ARROW: // <-ch
		return ctx.transferLoadElem(st, ctx.transferValue(st, instr.X), instr.Type())
	case token.NOT:
		if x := ctx.transferValue(st, instr.X); x.Constant != nil {
			return domain.Value{Constant: &domain.Const{Str: strconv.FormatBool(x.Constant.Str != "true")}}
		}
	case token.SUB:
		if x := ctx.transferValue(st, instr.X); x.Constant != nil {
			return domain.Value{Constant: &domain.Const{Str: strconv.FormatInt(-x.Constant.Num, 10), Num: -x.Constant.Num}}
		}
	case token.XOR:
		if x := ctx.transferValue(st, instr.X); x.Constant != nil {
			return domain.Value{Constant: &domain.Const{Str: strconv.FormatInt(^x.Constant.Num, 10), Num: ^x.Constant.Num}}
		}
	}
	if _, isPtr := instr.Type().Underlying().(*types.Pointer); isPtr {
		return ctx.transferUnknownOfValue(instr)
	}
	return domain.Value{}
}

// transferConstIndex is the constant index of an index value, if it has one.
func (ctx *fixpointContext) transferConstIndex(st *domain.State, index ssa.Value) (int, bool) {
	val := ctx.transferValue(st, index)
	if val.Constant != nil && val.Constant.Num >= 0 && val.Constant.Num < 1<<20 {
		return int(val.Constant.Num), true
	}
	return 0, false
}

// transferSlice is the value of a sub-slice: a view of the base
// object at the low bound's offset, so an element store through
// the view and a load through the base meet in the base cell.
func (ctx *fixpointContext) transferSlice(st *domain.State, instr *ssa.Slice) domain.Value {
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
	val := domain.BottomValue()
	for _, t := range x.Points.Tokens {
		if t < 0 {
			val.JoinInto(domain.TokenValue(t))
			continue
		}
		base := e.transferCellOfAddr(int(t))
		path := "@"
		if known {
			start := 0
			if len(base.Path) > 1 && base.Path[0] == '@' {
				start, _ = strconv.Atoi(base.Path[1:])
			}
			path = "@" + strconv.Itoa(start+offset)
		}
		val.JoinInto(domain.ObjectValue(e.AddrObj(base.Obj, path, instr.Type())))
	}
	if len(x.Points.Tokens) == 0 {
		return e.UnknownValue(instr.Type())
	}
	return val
}

// transferIndexPath is the cell path selection of an index: its constant
// value, or the summary "*".
func (ctx *fixpointContext) transferIndexPath(st *domain.State, index ssa.Value) string {
	if idx, ok := ctx.transferConstIndex(st, index); ok {
		return strconv.Itoa(idx)
	}
	return "*"
}

// transferInitCell initializes a cell of a newly made domain.Object to the zero
// value of its type. Where an earlier instance is kept live, the
// zero joins what the cell held; otherwise it replaces it.
func (ctx *fixpointContext) transferInitCell(st *domain.State, cell domain.Cell, typ types.Type, site int) {
	e := ctx.e
	e.recordCellType(cell, typ)
	zero := e.ZeroValue(typ, site)
	if e.Objects[cell.Obj].Loop && ctx.transferOtherLiveReference(st, cell.Obj, nil) {
		ctx.transferStoreCell(st, cell, zero, typ, false, false)
		return
	}
	ctx.transferStoreCell(st, cell, zero, typ, true, false)
}

// transferCellOfAddr is the cell an address domain.Object points to.
func (e *fixpointEngine) transferCellOfAddr(obj int) domain.Cell {
	o := e.Objects[obj]
	if o.Kind == domain.ObjectAddr {
		return domain.Cell{Obj: o.AddrBase, Path: o.AddrPath}
	}
	return domain.Cell{Obj: obj}
}

// load reads the value at the addresses addr may hold.
func (ctx *fixpointContext) transferLoad(st *domain.State, addr domain.Value, addrVal ssa.Value, typ types.Type) domain.Value {
	e := ctx.e
	if fact, ok := st.MustCellOf(addr, ctx.transferMustIdentity(addrVal)); ok {
		// The store through this same token set is the write
		// this load reads; the may cells keep what another
		// reference may read.
		return fact.Val.Clone()
	}
	val := domain.BottomValue()
	seen := false
	for _, t := range addr.Points.Tokens {
		seen = true
		switch t {
		case domain.TokenNil:
			// A load of nil panics; it gives nothing.
		case domain.TokenUnknown:
			val.JoinInto(e.UnknownValue(typ))
		default:
			val.JoinInto(ctx.transferLoadCell(st, e.transferCellOfAddr(int(t)), typ))
		}
	}
	if !seen {
		return e.UnknownValue(typ)
	}
	return val
}

// transferLoadElem reads the element cell of a slice, map or channel value.
func (ctx *fixpointContext) transferLoadElem(st *domain.State, x domain.Value, typ types.Type) domain.Value {
	e := ctx.e
	val := domain.BottomValue()
	seen := false
	for _, t := range x.Points.Tokens {
		seen = true
		switch t {
		case domain.TokenNil:
			val.JoinInto(e.ZeroValue(typ, -1))
		case domain.TokenUnknown:
			val.JoinInto(e.UnknownValue(typ))
		default:
			val.JoinInto(ctx.transferLoadCell(st, domain.Cell{Obj: e.transferCellOfAddr(int(t)).Obj, Path: "*"}, typ))
		}
	}
	if !seen {
		return e.UnknownValue(typ)
	}
	return val
}

// transferLoadCell reads a cell: its own value, joined with the
// weak writes of its may-alias writers. A cell no store has
// reached holds the zero value for an object the analysis made,
// and an unknown value of that cell's origin for an unknown
// object, a global, or a cell of one; the unknown value is
// materialized, so a later store and a later load meet in it.
func (ctx *fixpointContext) transferLoadCell(st *domain.State, cell domain.Cell, typ types.Type) domain.Value {
	e := ctx.e
	if !e.KeepType(typ) {
		return domain.Value{}
	}
	// The type is recorded at the load, as at a store: the
	// initial value a path join gives an absent cell is the
	// materialized value this load reads, not the unknown
	// token, so a load of a larger state is a larger value.
	e.recordCellType(cell, typ)
	if domain.IsComposite(typ) {
		// Assemble the fields from their cells when any is there.
		fields := domain.FieldTypes(typ)
		val := domain.Value{Fields: make(map[int]*domain.Value)}
		any := false
		for i, ft := range fields {
			if !e.KeepType(ft) {
				continue
			}
			sub := domain.Cell{Obj: cell.Obj, Path: domain.FieldPath(cell.Path, strconv.Itoa(i))}
			if _, ok := st.Cells[sub]; ok {
				any = true
			}
			f := ctx.transferLoadCell(st, sub, ft)
			val.Fields[i] = &f
		}
		if cur, ok := st.Cells[cell]; ok {
			for _, t := range cur.Points.Tokens {
				val.AddToken(t)
			}
			val.Fresh |= cur.Fresh
			if !any && len(cur.Fields) > 0 {
				return cur.Clone()
			}
		}
		return val
	}
	var val domain.Value
	if cur, ok := st.Cells[cell]; ok {
		val = cur
		// A constant-index element also holds what a store at a
		// computed index put in the summary cell.
		if sibling, ok := transferSummarySibling(cell); ok {
			if summary, ok := st.Cells[sibling]; ok {
				joined := val
				joined.JoinInto(summary)
				val = joined
			}
		}
	} else if obj := e.Objects[cell.Obj]; obj.Unknown || obj.Global {
		// Materialize the cell: what it holds is kept, and a
		// later weak store or strong update must see it. The
		// value is the unknown object of this cell as origin,
		// summarizing the instances the cell may hold over the
		// run, so two loads of it are the same object and a
		// store through one weak-writes the other.
		val = e.MaterializedValue(typ, cell)
		st.Cells[cell] = val
		e.registerCell(cell)
	} else if sibling, ok := transferSummarySibling(cell); ok && st.Cells[sibling].Points.Tokens != nil {
		val = st.Cells[sibling]
		joined := val
		joined.JoinInto(e.ZeroValue(typ, -1))
		val = joined
	} else {
		site := cell.Obj
		if cell.Path != "" {
			site = e.AddrObj(cell.Obj, cell.Path, typ)
		}
		val = e.ZeroValue(typ, site)
	}
	// A summary element cell also holds what stores at constant
	// indexes put in their cells: a copy or a range reads the
	// summary cell.
	if prefix, ok := transferSummaryPrefix(cell.Path); ok {
		for _, sibling := range e.cellsByObj[cell.Obj] {
			written, present := st.Cells[sibling]
			if !present || !transferConstantIndexPath(sibling.Path, prefix) {
				continue
			}
			joined := val
			joined.JoinInto(written)
			val = joined
		}
		for weakKey, writers := range st.WeakCells {
			if weakKey.TypeKey != e.Objects[cell.Obj].TypeKey ||
				!transferConstantIndexPath(weakKey.Path, prefix) {
				continue
			}
			for writer, written := range writers.Writers {
				if writer == cell.Obj {
					continue
				}
				if !e.Objects[writer].MayAliasClass() &&
					!e.Objects[cell.Obj].MayAliasClass() {
					continue
				}
				joined := val
				joined.JoinInto(written)
				val = joined
			}
		}
	}
	if domain.BasicType(typ) {
		// A basic cell is kept as a constant in its own cell
		// only, with no weak write to join.
		return val
	}
	// The weak writes of the may-alias writers: every writer but
	// this cell's object, a known-site writer counting only when
	// this object is of unknown class.
	key := domain.WeakKey{TypeKey: e.Objects[cell.Obj].TypeKey, Path: cell.Path}
	var weakWriters map[int]domain.Value
	if writers := st.WeakCells[key]; writers != nil {
		weakWriters = writers.Writers
	}
	for writer, written := range weakWriters {
		if writer == cell.Obj {
			continue
		}
		if !e.Objects[writer].MayAliasClass() &&
			!e.Objects[cell.Obj].MayAliasClass() {
			continue
		}
		joined := val
		joined.JoinInto(written)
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
func (ctx *fixpointContext) transferStore(st *domain.State, addr domain.Value, addrVal ssa.Value, val domain.Value, valVal ssa.Value, typ types.Type) {
	e := ctx.e
	var targets []domain.Cell
	seen := make(map[domain.Cell]bool)
	for _, t := range addr.Points.Tokens {
		var cell domain.Cell
		switch t {
		case domain.TokenNil:
			continue
		case domain.TokenUnknown:
			cell = domain.Cell{Obj: e.OriginObj("", transferAddrType(addrVal), false, nil, 0)}
		default:
			cell = e.transferCellOfAddr(int(t))
		}
		if !seen[cell] {
			seen[cell] = true
			targets = append(targets, cell)
		}
	}
	strong := len(addr.Points.Tokens) == 1 && len(targets) == 1 &&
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
		if e.Objects[cell.Obj].Global {
			escapes, havoc = true, true
		}
		if e.Objects[cell.Obj].MayAliasClass() {
			// A func literal stored where the caller may read
			// it escapes however exact the cell is, and the
			// address of a local stored there may be written
			// through by anyone who reads it.
			escapes = true
			for _, t := range val.Points.Tokens {
				if t >= 0 && e.Objects[t].SiteFn == ctx.fn &&
					(e.Objects[t].Kind == domain.ObjectAddr ||
						e.Objects[t].Kind == domain.ObjectCell) {
					havoc = true
				}
			}
		}
	}
	if escapes {
		ctx.transferEscapeFuncs(st, val)
	}
	if havoc {
		ctx.transferHavoc(st, transferCallPlan{args: []domain.Value{val}})
	}
	if valVal != nil {
		cells := append([]domain.Cell(nil), targets...)
		cells = append(cells, ctx.transferPlaceCells(st, valVal)...)
		st.SetMustAlias(transferMustLoadIdentity(ctx.transferMustIdentity(addrVal)),
			st.MustResolve(ctx.transferMustIdentity(valVal)), cells)
	}
	if !addr.HasToken(domain.TokenUnknown) && len(targets) > 0 {
		// Guarded by the address token set: a load through the
		// same set reads this store, however weak the may
		// update was. Set after havoc, which drops facts: the
		// store itself is the last write to its targets.
		e.SetMustCell(st, ctx.fn, addr, ctx.transferMustIdentity(addrVal), targets, val)
	}
}

// transferPlaceCells is the cells the value v was read
// from, where its derivation names a place: a load, a field
// or element of a loaded or held composite. A place alias
// names them beside the cells it was stored into, so a
// write to either place drops the alias. A value with no
// place derivation — a call result, a receive, a Phi —
// names none, and its token set is what guards the facts
// read through the alias.
func (ctx *fixpointContext) transferPlaceCells(st *domain.State, v ssa.Value) []domain.Cell {
	return ctx.transferPlaceCellsSeen(st, v, make(map[ssa.Value]bool))
}

func (ctx *fixpointContext) transferPlaceCellsSeen(st *domain.State, v ssa.Value, seen map[ssa.Value]bool) []domain.Cell {
	if v == nil || seen[v] {
		return nil
	}
	seen[v] = true
	var base []domain.Cell
	var step string
	switch v := v.(type) {
	case *ssa.UnOp:
		if v.Op != token.MUL {
			return nil
		}
		for _, t := range ctx.transferValue(st, v.X).Points.Tokens {
			if t >= 0 {
				base = append(base, ctx.e.transferCellOfAddr(int(t)))
			}
		}
		return base
	case *ssa.Field:
		base, step = ctx.transferPlaceCellsSeen(st, v.X, seen), strconv.Itoa(v.Field)
		if base == nil {
			for _, t := range ctx.transferValue(st, v.X).Points.Tokens {
				if t >= 0 {
					base = append(base, domain.Cell{Obj: int(t)})
				}
			}
		}
	case *ssa.Index:
		base, step = ctx.transferPlaceCellsSeen(st, v.X, seen), ctx.transferIndexPath(st, v.Index)
		if base == nil {
			for _, t := range ctx.transferValue(st, v.X).Points.Tokens {
				if t >= 0 {
					base = append(base, domain.Cell{Obj: int(t)})
				}
			}
		}
	case *ssa.Convert:
		return ctx.transferPlaceCellsSeen(st, v.X, seen)
	case *ssa.ChangeType:
		return ctx.transferPlaceCellsSeen(st, v.X, seen)
	case *ssa.ChangeInterface:
		return ctx.transferPlaceCellsSeen(st, v.X, seen)
	case *ssa.MakeInterface:
		return ctx.transferPlaceCellsSeen(st, v.X, seen)
	case *ssa.TypeAssert:
		return ctx.transferPlaceCellsSeen(st, v.X, seen)
	default:
		return nil
	}
	cells := make([]domain.Cell, 0, len(base))
	for _, cell := range base {
		cells = append(cells, domain.Cell{Obj: cell.Obj, Path: domain.FieldPath(cell.Path, step)})
	}
	return cells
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
func (ctx *fixpointContext) transferExactCell(st *domain.State, cell domain.Cell, exclude ...ssa.Value) bool {
	return ctx.transferExactObject(st, cell.Obj, exclude...) && !cell.IsSummary()
}

// transferExactObject reports whether obj is one instance a write
// through the excluded values may replace the state of, as
// transferExactCell says of a cell.
func (ctx *fixpointContext) transferExactObject(st *domain.State, obj int, exclude ...ssa.Value) bool {
	return ctx.transferExactObjectReachable(st, obj, nil, exclude...)
}

// transferExactObjectReachable is transferExactObject with the
// other-live-reference reachable set computed once by the caller,
// for a summary application asking about many objects at once.
//
//declscope:shared // the transfer, used by summary and check
func (ctx *fixpointContext) transferExactObjectReachable(st *domain.State, obj int, reachable map[int]bool, exclude ...ssa.Value) bool {
	e := ctx.e
	object := e.Objects[obj]
	if object.Global || st.Concurrent[obj] {
		return false
	}
	if object.Single {
		return true
	}
	if !object.Unknown && !object.Loop && object.SiteFn == ctx.fn {
		return true
	}
	if reachable != nil {
		return !reachable[obj]
	}
	return !ctx.transferOtherLiveReference(st, obj, exclude...)
}

// transferStoreElem writes val to the element cell of a slice, map or
// channel value, weakly: a summary cell stands for many elements.
func (ctx *fixpointContext) transferStoreElem(st *domain.State, x, val domain.Value, typ types.Type) {
	for _, t := range x.Points.Tokens {
		if t >= 0 {
			ctx.transferStoreCell(st, domain.Cell{Obj: ctx.e.transferCellOfAddr(int(t)).Obj, Path: "*"}, val, typ, false, true)
		}
	}
	ctx.transferEscapeFuncs(st, val)
}

// transferStoreCell writes val to cell, replacing it when strong and
// joining otherwise, and weak-writing the may-alias cells when
// weak holds: initializing a cell and storing a closure binding
// are not writes another reference sees, and do not weak-write. A
// composite value is distributed to the cells of its fields.
func (ctx *fixpointContext) transferStoreCell(st *domain.State, cell domain.Cell, val domain.Value, typ types.Type, strong, weak bool) {
	e := ctx.e
	if !e.KeepType(typ) {
		return
	}
	e.recordCellType(cell, typ)
	e.registerCell(cell)
	// A write to this cell may reach a guarded fact of another
	// guard; the store that establishes a fact re-records it
	// after its own writes (transferStore).
	e.DropMustCells(st, []domain.Cell{cell}, "")
	e.DropMustAliases(st, []domain.Cell{cell})
	st.DropMustByValue(val)
	ctx.writes.recordCell(cell)
	if e.writtenCells[ctx.fn] == nil {
		e.writtenCells[ctx.fn] = make(map[domain.Cell]bool)
	}
	e.writtenCells[ctx.fn][cell] = true
	if transferIsSummaryPath(cell.Path) {
		// A store at a computed index may write any element:
		// it joins the constant-index cells already there.
		for _, sibling := range e.cellsByObj[cell.Obj] {
			if _, present := st.Cells[sibling]; present && sibling != cell &&
				transferIsConstSibling(cell, sibling) {
				ctx.transferStoreCell(st, sibling, val, typ, false, weak)
			}
		}
	}
	if domain.IsComposite(typ) {
		if len(val.Points.Tokens) > 0 {
			// A composite value that is also a token — a
			// defined Logger, a struct value made by a
			// call — keeps its token in the base cell, so
			// a load and a conversion back read the same
			// object the store wrote.
			tokenVal := domain.Value{Points: val.Points, Fresh: val.Fresh}
			if strong {
				st.Cells[cell] = tokenVal
			} else if cur, ok := st.Cells[cell]; ok {
				joined := cur
				joined.JoinInto(tokenVal)
				st.Cells[cell] = joined
			} else {
				st.Cells[cell] = tokenVal
			}
		}
		for i, ft := range domain.FieldTypes(typ) {
			if !e.KeepType(ft) {
				continue
			}
			sub := domain.Cell{Obj: cell.Obj, Path: domain.FieldPath(cell.Path, strconv.Itoa(i))}
			f := e.ZeroValue(ft, -1)
			if field, ok := val.Fields[i]; ok {
				f = *field
			}
			ctx.transferStoreCell(st, sub, f, ft, strong, weak)
		}
		return
	}
	if weak && e.RelevantType(typ) {
		key := domain.WeakKey{TypeKey: e.Objects[cell.Obj].TypeKey, Path: cell.Path}
		st.WeakCellWrite(key, cell.Obj, val)
		ctx.writes.recordWeakCell(key, cell.Obj)
	}
	if strong {
		st.Cells[cell] = val
		return
	}
	if cur, ok := st.Cells[cell]; ok {
		joined := cur
		joined.JoinInto(val)
		st.Cells[cell] = joined
		return
	}
	// A weak store joins what the cell held before any store the
	// analysis saw: the zero value of a made object, an unknown
	// value of an unknown object or a global. The load also joins
	// the weak writes of the aliases, this store's included by
	// writer; its own writer is skipped there, and val joins here.
	joined := ctx.transferLoadCell(st, cell, typ)
	joined.JoinInto(val)
	st.Cells[cell] = joined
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
func transferSummarySibling(cell domain.Cell) (domain.Cell, bool) {
	path := cell.Path
	last := path
	prefix := ""
	for i := len(path) - 1; i >= 0; i-- {
		if path[i] == '.' {
			prefix, last = path[:i+1], path[i+1:]
			break
		}
	}
	if last == "" || last == "*" {
		return domain.Cell{}, false
	}
	for _, r := range last {
		if r < '0' || r > '9' {
			return domain.Cell{}, false
		}
	}
	return domain.Cell{Obj: cell.Obj, Path: prefix + "*"}, true
}

// transferIsConstSibling reports whether sibling is a constant-index cell
// beside the summary cell cell.
func transferIsConstSibling(cell, sibling domain.Cell) bool {
	functionSummary, ok := transferSummarySibling(sibling)
	return ok && functionSummary == cell
}

// transferFieldAddr is the address of a field of the structs x may point to.
func (ctx *fixpointContext) transferFieldAddr(st *domain.State, x domain.Value, xType types.Type, field int, resultType types.Type) domain.Value {
	e := ctx.e
	val := domain.BottomValue()
	for _, t := range x.Points.Tokens {
		switch t {
		case domain.TokenNil:
			val.JoinInto(domain.TokenValue(domain.TokenNil))
		case domain.TokenUnknown:
			base := e.OriginObj("", xType, false, nil, 0)
			val.JoinInto(domain.ObjectValue(e.AddrObj(base, strconv.Itoa(field), resultType)))
		default:
			base := e.transferCellOfAddr(int(t))
			path := domain.FieldPath(base.Path, strconv.Itoa(field))
			val.JoinInto(domain.ObjectValue(e.AddrObj(base.Obj, path, resultType)))
		}
	}
	if len(x.Points.Tokens) == 0 {
		return e.UnknownValue(resultType)
	}
	return val
}

// transferElemAddr is the address of an element of the slices or arrays x
// may hold, at the index path sel.
func (ctx *fixpointContext) transferElemAddr(st *domain.State, x domain.Value, xType types.Type, sel string, resultType types.Type) domain.Value {
	e := ctx.e
	val := domain.BottomValue()
	for _, t := range x.Points.Tokens {
		switch t {
		case domain.TokenNil:
			val.JoinInto(domain.TokenValue(domain.TokenNil))
		case domain.TokenUnknown:
			base := e.OriginObj("", xType, false, nil, 0)
			val.JoinInto(domain.ObjectValue(e.AddrObj(base, sel, resultType)))
		default:
			base := e.transferCellOfAddr(int(t))
			if len(base.Path) > 0 && base.Path[0] == '@' {
				// An element of a sub-slice view is at the
				// view's offset plus the index in the base.
				path := "*"
				if len(base.Path) > 1 && sel != "*" {
					offset, _ := strconv.Atoi(base.Path[1:])
					index, _ := strconv.Atoi(sel)
					path = strconv.Itoa(offset + index)
				}
				val.JoinInto(domain.ObjectValue(e.AddrObj(base.Obj, path, resultType)))
				continue
			}
			path := domain.FieldPath(base.Path, sel)
			// An element of a slice object is at its functionSummary or
			// constant-index cell, not under its deref cell.
			if base.Path == "" && e.Objects[t].Kind == domain.ObjectCell {
				path = sel
			}
			val.JoinInto(domain.ObjectValue(e.AddrObj(base.Obj, path, resultType)))
		}
	}
	if len(x.Points.Tokens) == 0 {
		return e.UnknownValue(resultType)
	}
	return val
}

// transferReachableObjects is the set of objects reachable from roots in
// st, through the cells of reachable objects. The cells of global
// objects in st are roots too when globalRoots holds, and those of
// unknown objects when unknownRoots holds: what they hold is kept
// whether or not a live value names them. A caller that asks what
// a call can reach passes false for both: a global or unknown cell
// the arguments do not reach is one the callee cannot name, and
// the weak writes cover its aliases. Counting every global as
// reached by every unseen call marked it concurrent, and a
// concurrent object may not guard a must-write fact, so a global
// field stored on both branches and read back still reported.
//
//declscope:shared // the transfer, used by summary and check
func (e *fixpointEngine) transferReachableObjects(st *domain.State, roots []domain.Value, unknownRoots, globalRoots bool, excludedCells map[domain.Cell]bool) map[int]bool {
	seen := make(map[int]bool, 16)
	queue := make([]int, 0, 16)
	var add func(val domain.Value)
	add = func(val domain.Value) {
		for _, t := range val.Points.Tokens {
			if obj, isObj := t.Object(); isObj && !seen[obj] {
				seen[obj] = true
				queue = append(queue, obj)
			}
		}
		for _, f := range val.Fields {
			add(*f)
		}
	}
	for _, root := range roots {
		add(root)
	}
	// Global cells are roots, and unknown cells when asked: what
	// they hold is kept whether or not a live value names them.
	var rootObjs []int
	if globalRoots {
		rootObjs = e.GlobalObjs
	}
	if unknownRoots {
		for cell := range st.Cells {
			if e.Objects[cell.Obj].Unknown && !excludedCells[cell] {
				if !seen[cell.Obj] {
					seen[cell.Obj] = true
					queue = append(queue, cell.Obj)
				}
				add(st.Cells[cell])
			}
		}
	}
	for _, obj := range rootObjs {
		for _, cell := range e.cellsByObj[obj] {
			if excludedCells[cell] {
				continue
			}
			if val, ok := st.Cells[cell]; ok {
				if !seen[obj] {
					seen[obj] = true
					queue = append(queue, obj)
				}
				add(val)
			}
		}
	}
	for len(queue) > 0 {
		obj := queue[len(queue)-1]
		queue = queue[:len(queue)-1]
		if e.Objects[obj].Kind == domain.ObjectAddr {
			base := e.Objects[obj].AddrBase
			if !seen[base] {
				seen[base] = true
				queue = append(queue, base)
			}
		}
		for _, cell := range e.cellsByObj[obj] {
			if val, ok := st.Cells[cell]; ok {
				add(val)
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
func (ctx *fixpointContext) transferOtherLiveReference(st *domain.State, obj int, exclude ...ssa.Value) bool {
	return ctx.transferOtherLiveReachable(st, exclude...)[obj]
}

// transferOtherLiveReachable is the set of objects reachable from
// a live value other than the excluded values, as
// transferOtherLiveReference says.
//
//declscope:shared // the transfer, used by summary and check
func (ctx *fixpointContext) transferOtherLiveReachable(st *domain.State, exclude ...ssa.Value) map[int]bool {
	excluded := make(map[ssa.Value]bool)
	for _, v := range exclude {
		if v != nil {
			excluded[v] = true
		}
	}
	var roots []domain.Value
	for v, val := range st.Vals {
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
	for _, d := range st.Deferred {
		for _, plan := range d.(*deferredSummaryAction).plans {
			roots = append(roots, plan.recv)
			roots = append(roots, plan.args...)
			roots = append(roots, plan.bindings...)
		}
	}
	// The cell an excluded value was loaded from holds the object
	// by construction; it is not another reference to it, unless
	// it is a global cell, which other code may change between
	// the two reads.
	excludedCells := make(map[domain.Cell]bool)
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
			for _, t := range ctx.transferValueOf(st, load.X).Points.Tokens {
				if t >= 0 {
					cell := ctx.e.transferCellOfAddr(int(t))
					if !ctx.e.Objects[cell.Obj].Global {
						excludedCells[cell] = true
					}
				}
			}
		}
	}
	return ctx.e.transferReachableObjects(st, roots, true, true, excludedCells)
}
