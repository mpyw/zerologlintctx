package abstract

import (
	"fmt"
	"go/token"
	"go/types"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// summary is what a function does, as a function of its entry state
// joined over every call: the value it returns, the state at its
// returns, and the cells and provenances it writes on some path
// (may) and on every path to a return (must).
//
//declscope:shared // fixpoint.go, transfer.go use it across the abstract interpretation
type functionSummary struct {
	ret       domainValue
	hasRet    bool
	exit      *domainState // cells and provenances at the returns, joined
	mayCells  map[domainCell]bool
	mustCells map[domainCell]bool
	mayProv   map[int]bool
	mustProv  map[int]bool
}

// summaryDeferredSeen is a defer statement and the state at it, kept so
// a deferred call in a function that never returns is still
// applied once the fixpoint settles.
//
//declscope:shared // fixpoint.go, transfer.go use it across the abstract interpretation
type summaryDeferredSeen struct {
	fn     *ssa.Function
	action *deferredSummaryAction
	state  *domainState
}

// deferredSummaryAction is a call registered by a defer statement, applied
// at each return after it. Its arguments are the values at the
// defer; the cells and provenances it reads are those at the return.
// A call through a value that may hold several func literals is one
// plan each.
//
//declscope:shared // domain.go, transfer.go use it across the abstract interpretation
type deferredSummaryAction struct {
	pos   token.Pos
	cc    *ssa.CallCommon
	plans []transferCallPlan
}

//declscope:shared // domain.go, fixpoint.go, transfer.go use it across the abstract interpretation
func (d *deferredSummaryAction) clone() *deferredSummaryAction {
	out := &deferredSummaryAction{pos: d.pos, cc: d.cc}
	for _, plan := range d.plans {
		out.plans = append(out.plans, plan.clone())
	}
	return out
}

// joinInto joins o into d and reports whether d changed. The two
// are registrations of the same defer statement on different paths.
//
//declscope:shared // domain.go, fixpoint.go, transfer.go use it across the abstract interpretation
func (d *deferredSummaryAction) joinInto(o *deferredSummaryAction) bool {
	changed := false
	for i := range d.plans {
		if i < len(o.plans) && d.plans[i].joinInto(o.plans[i]) {
			changed = true
		}
	}
	if len(o.plans) > len(d.plans) {
		for _, plan := range o.plans[len(d.plans):] {
			d.plans = append(d.plans, plan.clone())
		}
		changed = true
	}
	return changed
}

//declscope:shared // transfer.go use it across the abstract interpretation
func summaryCloneValues(vs []domainValue) []domainValue {
	if vs == nil {
		return nil
	}
	out := make([]domainValue, len(vs))
	for i, v := range vs {
		out[i] = v.clone()
	}
	return out
}

// applySummary applies the summary of fn at a call in state st: its
// may-writes join into st, its must-writes replace where the cell
// or object is exact in the caller, and its return value is the
// result. The weak writes of the exit state join by writer, as a
// write of the caller would: joining a summary's may-writes
// without their may-alias cells would leave a load of an alias
// silent on a write it may have taken. A must-write of a cell
// that may alias the argument but is not exact here — another
// instance of a returned holder is live — only joins, however
// exact its path is. exclude names the call's argument values,
// whose references are the instance the summary wrote. The entry
// state of fn has already been joined with st by the caller (see
// summaryJoinEntry).
//
//declscope:shared // transfer.go use it across the abstract interpretation
func (ctx *fixpointContext) applySummary(st *domainState, fn *ssa.Function, exclude []ssa.Value) domainValue {
	e := ctx.e
	if ctx.appliedSummaries != nil {
		ctx.appliedSummaries[fn] = true
	}
	sum := e.summaries[fn]
	if sum == nil || sum.exit == nil || sum.exit.bottom {
		// No return seen yet: the result is bottom, so the
		// fixpoint grows from nothing rather than from unknown.
		if summaryResultType(fn) == nil {
			return domainValue{}
		}
		return domainBottomValue()
	}
	for cell := range sum.mayCells {
		if val, ok := sum.exit.cells[cell]; ok {
			e.summaryJoinCell(st, cell, val)
		}
	}
	var reachable map[int]bool
	if len(sum.mustCells) > 0 || len(sum.mustProv) > 0 {
		reachable = ctx.transferOtherLiveReachable(st, exclude...)
	}
	for cell := range sum.mustCells {
		if val, ok := sum.exit.cells[cell]; ok && !cell.isSummary() &&
			ctx.transferExactObjectReachable(st, cell.obj, reachable, exclude...) {
			st.cells[cell] = val
		}
	}
	for obj := range sum.mayProv {
		st.prov[obj] = e.domainOwnProvOf(st, obj) | e.domainOwnProvOf(sum.exit, obj)
	}
	for obj := range sum.mustProv {
		if ctx.transferExactObjectReachable(st, obj, reachable, exclude...) {
			st.prov[obj] = e.domainOwnProvOf(sum.exit, obj)
		}
	}
	for key, writers := range sum.exit.weakCells {
		for writer, val := range writers {
			st.domainWeakCellWrite(key, writer, val)
		}
	}
	for typeKey, writers := range sum.exit.weakProv {
		for writer, prov := range writers {
			st.domainWeakProvWrite(typeKey, writer, prov)
		}
	}
	for obj := range sum.exit.concurrent {
		st.concurrent[obj] = true
	}
	if !sum.hasRet {
		return domainValue{}
	}
	return sum.ret.clone()
}

// summaryJoinCell joins val into the cell of st.
//
//declscope:shared // transfer.go use it across the abstract interpretation
func (e *fixpointEngine) summaryJoinCell(st *domainState, cell domainCell, val domainValue) {
	if cur, ok := st.cells[cell]; ok {
		joined := cur
		joined.joinInto(val)
		st.cells[cell] = joined
	} else {
		st.cells[cell] = val
	}
}

// summaryJoinEntry joins a call of fn into its entry state: the arguments
// and bindings as its parameters and free variables, and what fn
// can reach of st — the cells, provenances and concurrent objects
// reachable from the arguments, the bindings and globals, and the
// weak writes, which a load in fn joins whether or not the writer
// is reachable. A cell of a caller-local object the arguments do
// not reach is not copied in: fn cannot name it, and copying it
// is what made entry states grow package-wide on the corpus. It
// reports whether the entry state grew.
//
//declscope:shared // transfer.go use it across the abstract interpretation
func (e *fixpointEngine) summaryJoinEntry(fn *ssa.Function, st *domainState, args, bindings []domainValue) bool {
	entry := e.entries[fn]
	if entry == nil {
		entry = domainBottomState()
		e.entries[fn] = entry
	}
	call := domainNewState()
	for i, param := range fn.Params {
		if i < len(args) {
			call.vals[param] = args[i]
		} else {
			call.vals[param] = e.domainUnknownOriginValue(param.Type(), fmt.Sprintf("param:%p", param), true, fn)
		}
	}
	for i, free := range fn.FreeVars {
		if i < len(bindings) {
			call.vals[free] = bindings[i]
		} else {
			call.vals[free] = e.domainUnknownOriginValue(free.Type(), fmt.Sprintf("param:%p", free), true, fn)
		}
	}
	roots := make([]domainValue, 0, len(args)+len(bindings))
	roots = append(roots, args...)
	roots = append(roots, bindings...)
	reachable := e.transferReachableObjects(st, roots, false, nil, 3)
	// An entry state holds a bounded reachable graph: past the
	// cap a load materializes the unknown value and joins the
	// weak writes, as docs/REDESIGN.md states.
	if len(entry.cells) < 512 && e.rounds < 3 {
		for cell, val := range st.cells {
			if !reachable[cell.obj] {
				continue
			}
			// Only the shallow graph crosses a call: base
			// and first-field cells, globals, and zerolog
			// cells. Deeper cells materialize as unknown
			// in the callee and join the weak writes.
			if cell.path != "" && strings.Contains(cell.path, ".") &&
				!e.objects[cell.obj].global &&
				!summaryWeakZerologType(domainTypeString(e.cellTypes[cell])) {
				continue
			}
			call.cells[cell] = val
		}
		for obj, p := range st.prov {
			if reachable[obj] {
				call.prov[obj] = p
			}
		}
		for obj := range st.concurrent {
			if reachable[obj] {
				call.concurrent[obj] = true
			}
		}
	}
	// The weak writes fn can join are those of the types it can
	// name: the reachable objects' types, their field and
	// element types (a load in fn materializes those), and the
	// zerolog types. Copying the whole weak layer into every
	// entry is what made entry states grow package-wide.
	weakTypes := make(map[string]bool)
	for obj := range reachable {
		o := e.objects[obj]
		weakTypes[o.typeKey] = true
		if o.typ != nil {
			switch u := o.typ.Underlying().(type) {
			case *types.Pointer:
				weakTypes[domainTypeString(u.Elem())] = true
				if domainIsComposite(u.Elem()) {
					for _, ft := range domainFieldTypes(u.Elem()) {
						weakTypes[domainTypeString(ft)] = true
					}
				}
			case *types.Slice:
				weakTypes[domainTypeString(u.Elem())] = true
			case *types.Map:
				weakTypes[domainTypeString(u.Elem())] = true
			case *types.Chan:
				weakTypes[domainTypeString(u.Elem())] = true
			}
			if domainIsComposite(o.typ) {
				for _, ft := range domainFieldTypes(o.typ) {
					weakTypes[domainTypeString(ft)] = true
				}
			}
		}
	}
	if e.entryWeakIDs[fn][st.weakID] {
		return entry.joinInto(e, call, false)
	}
	if e.entryWeakIDs[fn] == nil {
		e.entryWeakIDs[fn] = make(map[int64]bool)
	}
	e.entryWeakIDs[fn][st.weakID] = true
	for key, writers := range st.weakCells {
		if e.rounds >= 3 && !summaryWeakZerologType(key.typeKey) {
			continue
		}
		if !weakTypes[key.typeKey] && !summaryWeakZerologType(key.typeKey) {
			continue
		}
		for writer, val := range writers {
			call.domainWeakCellWrite(key, writer, val)
		}
	}
	for typeKey, writers := range st.weakProv {
		if e.rounds >= 3 && !summaryWeakZerologType(typeKey) {
			continue
		}
		if !weakTypes[typeKey] && !summaryWeakZerologType(typeKey) {
			continue
		}
		for writer, prov := range writers {
			call.domainWeakProvWrite(typeKey, writer, prov)
		}
	}
	return entry.joinInto(e, call, false)
}

// summaryWeakZerologType reports whether a weak key's type is a
// zerolog type, whose weak writes every entry keeps.
func summaryWeakZerologType(typeKey string) bool {
	return strings.Contains(typeKey, "github.com/rs/zerolog.")
}

// summarySeedUnknown joins an unknown entry into fn: unknown parameters
// and free variables, in the cells and provenances of st. A
// declared function is seeded so, and a literal that escapes.
//
//declscope:shared // fixpoint.go use it across the abstract interpretation
func (e *fixpointEngine) summarySeedUnknown(fn *ssa.Function, st *domainState) bool {
	args := make([]domainValue, len(fn.Params))
	for i, param := range fn.Params {
		args[i] = e.domainUnknownOriginValue(param.Type(), fmt.Sprintf("param:%p", param), true, fn)
	}
	bindings := make([]domainValue, len(fn.FreeVars))
	for i, free := range fn.FreeVars {
		// A free variable keeps its binding when the closure
		// escapes: the binding is what it captured. Only the
		// parameters are the unknown caller's.
		if val, ok := st.vals[free]; ok {
			bindings[i] = val.clone()
		} else {
			bindings[i] = e.domainUnknownOriginValue(free.Type(), fmt.Sprintf("param:%p", free), true, fn)
		}
	}
	return e.summaryJoinEntry(fn, st, args, bindings)
}

// summaryResultType is the type of the result of fn, a tuple for several,
// or nil when it returns nothing.
func summaryResultType(fn *ssa.Function) types.Type {
	results := fn.Signature.Results()
	switch results.Len() {
	case 0:
		return nil
	case 1:
		return results.At(0).Type()
	}
	return results
}

// summaryEqual reports whether two summaries are the same.
//
//declscope:shared // fixpoint.go use it across the abstract interpretation
func summaryEqual(e *fixpointEngine, a, b *functionSummary) bool {
	if a == nil || b == nil {
		return a == b
	}
	if a.hasRet != b.hasRet || !a.ret.equal(b.ret) ||
		len(a.mayCells) != len(b.mayCells) || len(a.mustCells) != len(b.mustCells) ||
		len(a.mayProv) != len(b.mayProv) || len(a.mustProv) != len(b.mustProv) {
		return false
	}
	for c := range a.mayCells {
		if !b.mayCells[c] {
			return false
		}
	}
	for c := range a.mustCells {
		if !b.mustCells[c] {
			return false
		}
	}
	for obj := range a.mayProv {
		if !b.mayProv[obj] {
			return false
		}
	}
	for obj := range a.mustProv {
		if !b.mustProv[obj] {
			return false
		}
	}
	if a.exit.bottom || b.exit.bottom {
		return a.exit.bottom == b.exit.bottom
	}
	return a.exit.equal(e, b.exit)
}
