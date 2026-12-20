package abstract

import (
	"fmt"
	"go/token"
	"go/types"

	"golang.org/x/tools/go/ssa"

	"github.com/mpyw/zerologlintctx/internal/abstract/domain"
)

// summary is what a function does, as a function of its entry state
// joined over every call: the value it returns, the state at its
// returns, and the cells and provenances it writes on some path
// (may) and on every path to a return (must).
//
//declscope:shared // summaries, built by fixpoint and applied by transfer
type functionSummary struct {
	ret       domain.Value
	hasRet    bool
	exit      *domain.State // cells and provenances at the returns, joined
	mayCells  map[domain.Cell]bool
	mustCells map[domain.Cell]bool
	mayProv   map[int]bool
	mustProv  map[int]bool
}

// summaryDeferredSeen is a defer statement and the state at it, kept so
// a deferred call in a function that never returns is still
// applied once the fixpoint settles.
//
//declscope:shared // summaries, built by fixpoint and applied by transfer
type summaryDeferredSeen struct {
	fn     *ssa.Function
	action *deferredSummaryAction
	state  *domain.State
}

// deferredSummaryAction is a call registered by a defer statement, applied
// at each return after it. Its arguments are the values at the
// defer; the cells and provenances it reads are those at the return.
// A call through a value that may hold several func literals is one
// plan each.
//
//declscope:shared // summaries, built by fixpoint and applied by transfer
type deferredSummaryAction struct {
	pos   token.Pos
	cc    *ssa.CallCommon
	plans []transferCallPlan
}

// Clone is domain.DeferredAction's clone.
func (d *deferredSummaryAction) Clone() domain.DeferredAction {
	out := &deferredSummaryAction{pos: d.pos, cc: d.cc}
	for _, plan := range d.plans {
		out.plans = append(out.plans, plan.clone())
	}
	return out
}

// JoinInto joins other into d and reports whether d changed. The
// two are registrations of the same defer statement on different
// paths.
func (d *deferredSummaryAction) JoinInto(other domain.DeferredAction) bool {
	o := other.(*deferredSummaryAction)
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

//declscope:shared // summaries, built by fixpoint and applied by transfer
func summaryCloneValues(vs []domain.Value) []domain.Value {
	if vs == nil {
		return nil
	}
	out := make([]domain.Value, len(vs))
	for i, v := range vs {
		out[i] = v.Clone()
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
//declscope:shared // summaries, built by fixpoint and applied by transfer
func (ctx *fixpointContext) applySummary(st *domain.State, fn *ssa.Function, exclude []ssa.Value) domain.Value {
	e := ctx.e
	if ctx.appliedSummaries != nil {
		ctx.appliedSummaries[fn] = true
	}
	sum := e.summaries[fn]
	if sum == nil || sum.exit == nil || sum.exit.Bottom {
		// No return seen yet: the result is bottom, so the
		// fixpoint grows from nothing rather than from unknown.
		if summaryResultType(fn) == nil {
			return domain.Value{}
		}
		return domain.BottomValue()
	}
	for cell := range sum.mayCells {
		if val, ok := sum.exit.Cells[cell]; ok {
			e.summaryJoinCell(st, cell, val)
		}
	}
	var reachable map[int]bool
	if len(sum.mustCells) > 0 || len(sum.mustProv) > 0 {
		reachable = ctx.transferOtherLiveReachable(st, exclude...)
	}
	for cell := range sum.mustCells {
		if val, ok := sum.exit.Cells[cell]; ok && !cell.IsSummary() &&
			ctx.transferExactObjectReachable(st, cell.Obj, reachable, exclude...) {
			st.Cells[cell] = val
			e.registerCell(cell)
		}
	}
	for obj := range sum.mayProv {
		st.Prov[obj] = e.OwnProvOf(st, obj) | e.OwnProvOf(sum.exit, obj)
	}
	for obj := range sum.mustProv {
		if ctx.transferExactObjectReachable(st, obj, reachable, exclude...) {
			st.Prov[obj] = e.OwnProvOf(sum.exit, obj)
		}
	}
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
	// The call may write what its summary names and, through
	// aliases, what it does not: guarded facts of the caller
	// do not survive it. The facts present at all its returns
	// are installed instead, guarded by the same token sets.
	st.ClearMust()
	for key, fact := range sum.exit.MustCells {
		if st.MustCells == nil {
			st.MustCells = make(map[string]domain.MustCell)
		}
		st.MustCells[key] = fact
	}
	for key, prov := range sum.exit.MustProv {
		if st.MustProv == nil {
			st.MustProv = make(map[string]domain.Prov)
		}
		st.MustProv[key] = prov
	}
	for key, alias := range sum.exit.MustAlias {
		if st.MustAlias == nil {
			st.MustAlias = make(map[string]string)
		}
		st.MustAlias[key] = alias
	}
	if !sum.hasRet {
		return domain.Value{}
	}
	return sum.ret.Clone()
}

// summaryJoinCell joins val into the cell of st.
//
//declscope:shared // summaries, built by fixpoint and applied by transfer
func (e *fixpointEngine) summaryJoinCell(st *domain.State, cell domain.Cell, val domain.Value) {
	e.registerCell(cell)
	if cur, ok := st.Cells[cell]; ok {
		joined := cur
		joined.JoinInto(val)
		st.Cells[cell] = joined
	} else {
		st.Cells[cell] = val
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
//declscope:shared // summaries, built by fixpoint and applied by transfer
func (e *fixpointEngine) summaryJoinEntry(fn *ssa.Function, st *domain.State, args, bindings []domain.Value) bool {
	entry := e.entries[fn]
	if entry == nil {
		entry = domain.BottomState()
		e.entries[fn] = entry
	}
	// The call state is joined into the entry and dropped; it
	// holds only the maps the join reads, sized for the call.
	call := &domain.State{
		Vals:       make(map[ssa.Value]domain.Value, len(fn.Params)+len(fn.FreeVars)),
		Cells:      make(map[domain.Cell]domain.Value, 64),
		Prov:       make(map[int]domain.Prov, 16),
		Concurrent: make(map[int]bool, 16),
		MustCells:  make(map[string]domain.MustCell, len(st.MustCells)),
		MustProv:   make(map[string]domain.Prov, len(st.MustProv)),
		MustAlias:  make(map[string]string, len(st.MustAlias)),
	}
	for i, param := range fn.Params {
		if !e.KeepType(param.Type()) {
			continue
		}
		if i < len(args) {
			call.Vals[param] = args[i]
		} else {
			call.Vals[param] = e.UnknownOriginValue(param.Type(), fmt.Sprintf("param:%p", param), true, fn)
		}
	}
	for i, free := range fn.FreeVars {
		if !e.KeepType(free.Type()) {
			continue
		}
		if i < len(bindings) {
			call.Vals[free] = bindings[i]
		} else {
			call.Vals[free] = e.UnknownOriginValue(free.Type(), fmt.Sprintf("param:%p", free), true, fn)
		}
	}
	roots := make([]domain.Value, 0, len(args)+len(bindings))
	roots = append(roots, args...)
	roots = append(roots, bindings...)
	reachable := e.transferReachableObjects(st, roots, false, true, nil)
	for obj := range reachable {
		for _, cell := range e.cellsByObj[obj] {
			if val, ok := st.Cells[cell]; ok {
				call.Cells[cell] = val
			}
		}
		if prov, ok := st.Prov[obj]; ok {
			call.Prov[obj] = prov
		}
		if st.Concurrent[obj] {
			call.Concurrent[obj] = true
		}
	}
	// The must-write facts the call can reach cross into the
	// entry, guarded as they were: a global field stored before
	// an IIFE is what the literal reads, and a captured holder is
	// the holder the maker held. Facts intersect where entries
	// join, so a fact only one call carries, or carries with
	// another value, does not survive the join of the calls; a
	// seed from an unknown caller carries none and clears them.
	for key, fact := range st.MustCells {
		for _, cell := range fact.Cells {
			if reachable[cell.Obj] || e.Objects[cell.Obj].Global {
				call.MustCells[key] = fact
				break
			}
		}
	}
	for key, prov := range st.MustProv {
		for _, t := range domain.MustTokens(key) {
			if t < 0 || reachable[int(t)] || e.Objects[t].Global {
				call.MustProv[key] = prov
				break
			}
		}
	}
	for key, alias := range st.MustAlias {
		call.MustAlias[key] = alias
	}
	// The global state joins every entry, as joinGlobalsIntoEntries
	// joins it into the entries that already exist.
	for cell, val := range e.globalsJoinedCells() {
		call.Cells[cell] = val
	}
	for obj, prov := range e.globals.Prov {
		call.Prov[obj] = prov
	}
	// The weak layer crosses the call whole: a load in fn joins
	// the weak writes of its aliases, whichever function wrote
	// them. It is shared, not copied, and a layer already joined
	// into this entry is not joined again.
	if !e.entryWeakIDs[fn][st.WeakID] {
		if e.entryWeakIDs[fn] == nil {
			e.entryWeakIDs[fn] = make(map[int64]bool)
		}
		e.entryWeakIDs[fn][st.WeakID] = true
		call.WeakCells, call.WeakProv = st.WeakCells, st.WeakProv
		call.WeakID, call.WeakShared = st.WeakID, true
		st.WeakShared = true
	}
	if entry.JoinInto(&e.Table, call, false) {
		e.entryVersions[fn]++
		e.dirty = true
		return true
	}
	return false
}

// summarySeedUnknown joins an unknown entry into fn: unknown parameters
// and free variables, in the cells and provenances of st. A
// declared function is seeded so, and a literal that escapes.
//
//declscope:shared // summaries, built by fixpoint and applied by transfer
func (e *fixpointEngine) summarySeedUnknown(fn *ssa.Function, st *domain.State) bool {
	args := make([]domain.Value, len(fn.Params))
	for i, param := range fn.Params {
		args[i] = e.UnknownOriginValue(param.Type(), fmt.Sprintf("param:%p", param), true, fn)
	}
	bindings := make([]domain.Value, len(fn.FreeVars))
	for i, free := range fn.FreeVars {
		// A free variable keeps its binding when the closure
		// escapes: the binding is what it captured. Only the
		// parameters are the unknown caller's.
		if val, ok := st.Vals[free]; ok {
			bindings[i] = val.Clone()
		} else {
			bindings[i] = e.UnknownOriginValue(free.Type(), fmt.Sprintf("param:%p", free), true, fn)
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

// summaryAccumulate joins a new summary into the one before it:
// the exit state and the return value join, the may-writes union
// and the must-writes intersect. A summary is not replaced by
// the next round's: the transfer is not monotone in the summary
// it applies — a strong update or a nil refinement in a callee
// can take a token out of a cell one round and put it back the
// next, through a recursive call — and replacing oscillates
// between the two instead of settling. Accumulating is the
// least fixpoint of the same equations, as the entry states
// already accumulate over calls.
//
//declscope:shared // summaries, built by fixpoint and applied by transfer
func summaryAccumulate(e *fixpointEngine, old, sum *functionSummary) *functionSummary {
	out := &functionSummary{
		hasRet:    old.hasRet || sum.hasRet,
		mayCells:  make(map[domain.Cell]bool, len(old.mayCells)+len(sum.mayCells)),
		mustCells: make(map[domain.Cell]bool, len(old.mustCells)),
		mayProv:   make(map[int]bool, len(old.mayProv)+len(sum.mayProv)),
		mustProv:  make(map[int]bool, len(old.mustProv)),
	}
	out.ret = old.ret
	out.ret.JoinInto(sum.ret)
	for c := range old.mayCells {
		out.mayCells[c] = true
	}
	for c := range sum.mayCells {
		out.mayCells[c] = true
	}
	for c := range old.mustCells {
		if sum.mustCells[c] {
			out.mustCells[c] = true
		}
	}
	for obj := range old.mayProv {
		out.mayProv[obj] = true
	}
	for obj := range sum.mayProv {
		out.mayProv[obj] = true
	}
	for obj := range old.mustProv {
		if sum.mustProv[obj] {
			out.mustProv[obj] = true
		}
	}
	switch {
	case old.exit == nil || old.exit.Bottom:
		out.exit = sum.exit
	case sum.exit == nil || sum.exit.Bottom:
		out.exit = old.exit
	default:
		out.exit = old.exit.Clone()
		out.exit.JoinInto(&e.Table, sum.exit, false)
		// The must-write facts and aliases of the exit are the
		// latest round's, not the intersection over rounds: an
		// early round whose callee summary was not yet built
		// holds no fact, and intersecting with it would keep
		// every later fact out however the entry grows. The
		// latest round is the one built from the largest entry,
		// and a fact that appears or changes moves the summary
		// version, so callers reapply it.
		out.exit.MustCells = sum.exit.MustCells
		out.exit.MustProv = sum.exit.MustProv
		out.exit.MustAlias = sum.exit.MustAlias
		out.exit.MustID, out.exit.MustShared = sum.exit.MustID, true
		sum.exit.MustShared = true
	}
	return out
}

// summaryEqual reports whether two summaries are the same.
//
//declscope:shared // summaries, built by fixpoint and applied by transfer
func summaryEqual(e *fixpointEngine, a, b *functionSummary) bool {
	if a == nil || b == nil {
		return a == b
	}
	if a.hasRet != b.hasRet || !a.ret.Equal(b.ret) ||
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
	if a.exit.Bottom || b.exit.Bottom {
		return a.exit.Bottom == b.exit.Bottom
	}
	return a.exit.Equal(&e.Table, b.exit)
}

// summaryExitMustEqual reports whether the must-write facts of
// two exit states are the same facts with the same values: the
// accumulation takes the latest round's facts, so an old summary
// is the accumulated one only where they already agree.
//
//declscope:shared // summaries, built by fixpoint and applied by transfer
func summaryExitMustEqual(a, b *domain.State) bool {
	if a.Bottom || b.Bottom {
		return a.Bottom == b.Bottom
	}
	if len(a.MustCells) != len(b.MustCells) || len(a.MustProv) != len(b.MustProv) ||
		len(a.MustAlias) != len(b.MustAlias) {
		return false
	}
	for key, fact := range a.MustCells {
		other, ok := b.MustCells[key]
		if !ok || !fact.Val.Equal(other.Val) || len(fact.Cells) != len(other.Cells) {
			return false
		}
		for i, cell := range fact.Cells {
			if other.Cells[i] != cell {
				return false
			}
		}
	}
	for key, prov := range a.MustProv {
		if b.MustProv[key] != prov {
			return false
		}
	}
	for key, alias := range a.MustAlias {
		if b.MustAlias[key] != alias {
			return false
		}
	}
	return true
}
