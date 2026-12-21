//declscope:namespace fixpoint

// The cross-function facts the iteration reads and writes:
// call edges, escapes, registered cells and the joined globals.

package abstract

import (
	"go/types"

	"golang.org/x/tools/go/ssa"

	"github.com/mpyw/zerologlintctx/internal/abstract/domain"
)

// recordCallEdge records that caller may call callee, for deciding
// which findings a context in scope reaches.
//
//declscope:shared // the engine the other stages run on
func (e *fixpointEngine) recordCallEdge(caller, callee *ssa.Function) {
	if caller == nil || callee == nil {
		return
	}
	if e.callEdges[caller] == nil {
		e.callEdges[caller] = make(map[*ssa.Function]bool)
	}
	e.callEdges[caller][callee] = true
}

// registerCell records cell in the per-object registry, once.
//
//declscope:shared // the engine the other stages run on
func (e *fixpointEngine) registerCell(cell domain.Cell) {
	if e.cellSeen[cell] {
		return
	}
	e.cellSeen[cell] = true
	e.cellsByObj[cell.Obj] = append(e.cellsByObj[cell.Obj], cell)
}

// recordCellType records the type of cell. The initial value of
// a global cell is read from its type where the globals join an
// entry, so a type recorded for one makes that join stale.
//
//declscope:shared // the engine the other stages run on
func (e *fixpointEngine) recordCellType(cell domain.Cell, typ types.Type) {
	if e.CellTypes[cell] == typ {
		return
	}
	e.CellTypes[cell] = typ
	if e.Objects[cell.Obj].Global {
		e.globalsStale = true
	}
}

// markEscaped records that the literal obj escapes: the function
// that made it is re-analyzed, so its returns join the literal's
// entry.
//
//declscope:shared // the engine the other stages run on
func (e *fixpointEngine) markEscaped(obj int) {
	if e.escaped[obj] {
		return
	}
	e.escaped[obj] = true
	if maker := e.Objects[obj].SiteFn; maker != nil {
		e.makerVersions[maker]++
	}
}

// globalsJoinedCells is the global cells joined with their
// initial values, as an entry reads them: what another package
// stored there is part of what a load reads. It is rebuilt when
// the global state grew or a global cell's type was recorded,
// and the version counts the rebuilds.
//
//declscope:shared // the engine the other stages run on
func (e *fixpointEngine) globalsJoinedCells() map[domain.Cell]domain.Value {
	if !e.globalsStale {
		return e.globalsJoined
	}
	e.globalsStale = false
	e.globalsVersion++
	joined := make(map[domain.Cell]domain.Value, len(e.globals.Cells))
	for cell, val := range e.globals.Cells {
		v := val.Clone()
		v.JoinInto(e.InitialCellValue(cell))
		joined[cell] = v
	}
	e.globalsJoined = joined
	return joined
}

// joinGlobalsIntoEntries joins the global state into every entry
// state, and reports whether any entry grew. An entry that has
// joined the current globals is not joined again: entry states
// only grow, and joining the same globals into a grown entry
// changes nothing the first join did not.
func (e *fixpointEngine) joinGlobalsIntoEntries() bool {
	if len(e.globals.Cells) == 0 && len(e.globals.Prov) == 0 {
		return false
	}
	call := &domain.State{
		Cells:      e.globalsJoinedCells(),
		Prov:       e.globals.Prov,
		Concurrent: e.globals.Concurrent,
	}
	changed := false
	for fn, entry := range e.entries {
		if entry == nil || entry.Bottom {
			continue
		}
		if e.entryGlobalsVersions[fn] == e.globalsVersion {
			continue
		}
		e.entryGlobalsVersions[fn] = e.globalsVersion
		if entry.JoinIntoMust(&e.ObjectTable, call, false, false) {
			e.entryVersions[fn]++
			changed = true
		}
	}
	return changed
}

// contributeGlobals joins what a function's returns hold in
// global cells, and the provenance of what those cells hold,
// into the global state.
func (e *fixpointEngine) contributeGlobals(returnStates []*domain.State) {
	for _, ret := range returnStates {
		for cell, val := range ret.Cells {
			if !e.Objects[cell.Obj].Global {
				continue
			}
			if cur, ok := e.globals.Cells[cell]; ok {
				joined := cur.Clone()
				if joined.JoinInto(val) {
					e.globals.Cells[cell] = joined
					e.globalsStale = true
				}
			} else {
				e.globals.Cells[cell] = val.Clone()
				e.globalsStale = true
			}
			var addProv func(v domain.Value)
			addProv = func(v domain.Value) {
				for _, t := range v.Points.Tokens {
					if t >= 0 {
						if prov, ok := ret.Prov[int(t)]; ok && e.globals.Prov[int(t)]|prov != e.globals.Prov[int(t)] {
							e.globals.Prov[int(t)] |= prov
							e.globalsStale = true
						}
					}
				}
				for _, f := range v.Fields {
					addProv(*f)
				}
			}
			addProv(val)
		}
		for obj := range ret.Concurrent {
			if e.Objects[obj].Global && !e.globals.Concurrent[obj] {
				e.globals.Concurrent[obj] = true
				e.globalsStale = true
			}
		}
	}
}
