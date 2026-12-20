// The abstract state, its weak layer and its join.
//
//declscope:namespace domain
package abstract

import (
	"golang.org/x/tools/go/ssa"
	"sync/atomic"
)

// domainState is the abstract state at a program point.
//
//declscope:shared // the abstract domain, read by every other stage
type domainState struct {
	bottom     bool
	vals       map[ssa.Value]domainValue
	cells      map[domainCell]domainValue
	prov       map[int]domainProv
	concurrent map[int]bool // objects a goroutine or escaping closure may write
	deferred   map[ssa.Instruction]*deferredSummaryAction
	// weakCells is the weak writes to cells, by key and writer.
	weakCells map[domainWeakKey]map[int]domainValue
	// weakProv is the weak provenance writes, by object type and
	// writer.
	weakProv map[string]map[int]domainProv
	// weakID identifies the weak layer, shared between clones
	// until a write copies it (weakShared).
	weakID     int64
	weakShared bool
}

// domainWeakNextID is the next weak layer identity.
var domainWeakNextID atomic.Int64

// domainWeakCopy copies the weak layer of s for writing, when it
// is shared with a clone.
func (s *domainState) domainWeakCopy() {
	if !s.weakShared {
		return
	}
	weakCells := make(map[domainWeakKey]map[int]domainValue, len(s.weakCells))
	for key, writers := range s.weakCells {
		copied := make(map[int]domainValue, len(writers))
		for writer, val := range writers {
			copied[writer] = val
		}
		weakCells[key] = copied
	}
	weakProv := make(map[string]map[int]domainProv, len(s.weakProv))
	for typeKey, writers := range s.weakProv {
		copied := make(map[int]domainProv, len(writers))
		for writer, prov := range writers {
			copied[writer] = prov
		}
		weakProv[typeKey] = copied
	}
	s.weakCells, s.weakProv = weakCells, weakProv
	s.weakShared = false
	s.weakID = domainWeakNextID.Add(1)
}

// domainWeakCellWrite weak-writes val into the cells key names, by
// writer, and reports whether the state changed.
//
//declscope:shared // the abstract domain, read by every other stage
func (s *domainState) domainWeakCellWrite(key domainWeakKey, writer int, val domainValue) bool {
	writers := s.weakCells[key]
	if cur, ok := writers[writer]; ok {
		joined := cur
		if !joined.joinInto(val) {
			return false
		}
		s.domainWeakCopy()
		s.weakCells[key][writer] = joined
		return true
	}
	s.domainWeakCopy()
	if s.weakCells == nil {
		s.weakCells = make(map[domainWeakKey]map[int]domainValue)
	}
	writers = s.weakCells[key]
	if writers == nil {
		writers = make(map[int]domainValue)
		s.weakCells[key] = writers
	}
	writers[writer] = val
	return true
}

// domainWeakProvWrite weak-writes prov into the provenance of the
// objects of typeKey, by writer, and reports whether the state
// changed.
//
//declscope:shared // the abstract domain, read by every other stage
func (s *domainState) domainWeakProvWrite(typeKey string, writer int, prov domainProv) bool {
	if prov == 0 {
		return false
	}
	if writers := s.weakProv[typeKey]; writers != nil {
		if _, ok := writers[writer]; ok && writers[writer]|prov == writers[writer] {
			return false
		}
	}
	s.domainWeakCopy()
	if s.weakProv == nil {
		s.weakProv = make(map[string]map[int]domainProv)
	}
	writers := s.weakProv[typeKey]
	if writers == nil {
		writers = make(map[int]domainProv)
		s.weakProv[typeKey] = writers
	}
	writers[writer] |= prov
	return true
}

// domainBottomState is the state no run reaches.
//
//declscope:shared // the abstract domain, read by every other stage
func domainBottomState() *domainState {
	return &domainState{bottom: true}
}

// domainNewState is an empty reachable state.
//
//declscope:shared // the abstract domain, read by every other stage
func domainNewState() *domainState {
	return &domainState{
		vals:       make(map[ssa.Value]domainValue),
		cells:      make(map[domainCell]domainValue),
		prov:       make(map[int]domainProv),
		concurrent: make(map[int]bool),
		deferred:   make(map[ssa.Instruction]*deferredSummaryAction),
		weakCells:  make(map[domainWeakKey]map[int]domainValue),
		weakProv:   make(map[string]map[int]domainProv),
		weakID:     domainWeakNextID.Add(1),
	}
}

// clone returns a copy of s. The values are copied by struct; a
// join copies a token slice or field map before it grows either.
//
//declscope:shared // the abstract domain, read by every other stage
func (s *domainState) clone() *domainState {
	if s.bottom {
		return domainBottomState()
	}
	out := domainNewState()
	for v, val := range s.vals {
		out.vals[v] = val
	}
	for c, val := range s.cells {
		out.cells[c] = val
	}
	for o, p := range s.prov {
		out.prov[o] = p
	}
	for o := range s.concurrent {
		out.concurrent[o] = true
	}
	for instr, d := range s.deferred {
		out.deferred[instr] = d.clone()
	}
	out.weakCells, out.weakProv = s.weakCells, s.weakProv
	out.weakID = s.weakID
	out.weakShared = true
	s.weakShared = true
	return out
}

// joinInto joins o into s, in place, and reports whether s changed.
// A path join is the merge of two paths: a cell or provenance
// present on one side and absent on the other joins its initial
// value there, when the object is unknown or global — a store or
// a Ctx call on one branch only does not erase what the cell held
// on the other. A site object keeps what the side that made it
// gives it: its absence is the path, or the iteration, where it
// was not made yet, and the Phi that reads it holds nil there. An entry join is accumulation over calls, not a path
// merge, and joins no initial value: a cell absent from one call
// is one that call cannot reach.
//
//declscope:shared // the abstract domain, read by every other stage
func (s *domainState) joinInto(e *fixpointEngine, o *domainState, pathJoin bool) bool {
	if o.bottom {
		return false
	}
	if s.bottom {
		*s = *o.clone()
		return true
	}
	changed := false
	for v, val := range o.vals {
		if cur, ok := s.vals[v]; ok {
			joined := cur
			if joined.joinInto(val) {
				s.vals[v] = joined
				changed = true
			}
		} else {
			s.vals[v] = val
			changed = true
		}
	}
	for c, val := range o.cells {
		if cur, ok := s.cells[c]; ok {
			joined := cur
			if joined.joinInto(val) {
				s.cells[c] = joined
				changed = true
			}
		} else {
			joined := val
			if pathJoin {
				joined.joinInto(e.domainInitialCellValue(c))
			}
			s.cells[c] = joined
			changed = true
		}
	}
	if pathJoin {
		for c, val := range s.cells {
			if _, ok := o.cells[c]; !ok {
				joined := val
				if joined.joinInto(e.domainInitialCellValue(c)) {
					s.cells[c] = joined
					changed = true
				}
			}
		}
	}
	for obj, p := range o.prov {
		if _, ok := s.prov[obj]; !ok && pathJoin {
			p |= e.domainInitialProv(obj)
		}
		if s.prov[obj]|p != s.prov[obj] {
			s.prov[obj] |= p
			changed = true
		}
	}
	if pathJoin {
		for obj, p := range s.prov {
			if _, ok := o.prov[obj]; !ok {
				if joined := p | e.domainInitialProv(obj); joined != p {
					s.prov[obj] = joined
					changed = true
				}
			}
		}
	}
	for obj := range o.concurrent {
		if !s.concurrent[obj] {
			s.concurrent[obj] = true
			changed = true
		}
	}
	for instr, d := range o.deferred {
		if cur, ok := s.deferred[instr]; ok {
			if cur.joinInto(d) {
				changed = true
			}
		} else {
			s.deferred[instr] = d.clone()
			changed = true
		}
	}
	if s.weakID != 0 && s.weakID == o.weakID {
		return changed
	}
	if len(s.weakCells) == 0 && len(s.weakProv) == 0 &&
		(len(o.weakCells) > 0 || len(o.weakProv) > 0) {
		s.weakCells, s.weakProv = o.weakCells, o.weakProv
		s.weakID, s.weakShared = o.weakID, true
		o.weakShared = true
		return true
	}
	for key, writers := range o.weakCells {
		for writer, val := range writers {
			if s.domainWeakCellWrite(key, writer, val) {
				changed = true
			}
		}
	}
	for typeKey, writers := range o.weakProv {
		for writer, prov := range writers {
			if s.domainWeakProvWrite(typeKey, writer, prov) {
				changed = true
			}
		}
	}
	return changed
}

// equal reports whether s and o are the same state.
//
//declscope:shared // the abstract domain, read by every other stage
func (s *domainState) equal(e *fixpointEngine, o *domainState) bool {
	if s.bottom || o.bottom {
		return s.bottom == o.bottom
	}
	probe := s.clone()
	return !probe.joinInto(e, o, false) && len(s.vals) == len(o.vals) &&
		len(s.cells) == len(o.cells) && len(s.prov) == len(o.prov) &&
		len(s.weakCells) == len(o.weakCells) && len(s.weakProv) == len(o.weakProv)
}

// domainProvOf is the provenance of obj in s: its own, or its
// default, joined with the weak provenance writes of its type by
// every writer but itself, a known-site writer counting only when
// obj is of unknown class. That join is the may-alias fan-out of
// an in-place write, read where the provenance is read.
//
//declscope:shared // the abstract domain, read by every other stage
func (e *fixpointEngine) domainProvOf(s *domainState, obj int) domainProv {
	prov := e.objects[obj].defaultProv
	if p, ok := s.prov[obj]; ok && p != 0 {
		prov = p
	}
	for writer, written := range s.weakProv[e.objects[obj].typeKey] {
		if writer == obj {
			continue
		}
		if !e.objects[writer].domainMayAliasClass() &&
			!e.objects[obj].domainMayAliasClass() {
			continue
		}
		prov |= written
	}
	return prov
}

// domainOwnProvOf is the provenance of obj in s without the weak
// writes of its aliases: what a strong update replaces, keeping
// what it keeps of the object's own state.
//
//declscope:shared // the abstract domain, read by every other stage
func (e *fixpointEngine) domainOwnProvOf(s *domainState, obj int) domainProv {
	if p, ok := s.prov[obj]; ok && p != 0 {
		return p
	}
	return e.objects[obj].defaultProv
}

// domainInitialCellValue is what a cell holds before any store the
// analysis saw, for a path join: an unknown value for an unknown
// or global object, and bottom for a site, whose absence on a
// path is the path where it was not made.
//
//declscope:shared // the abstract domain, read by every other stage
func (e *fixpointEngine) domainInitialCellValue(cell domainCell) domainValue {
	obj := e.objects[cell.obj]
	typ := e.cellTypes[cell]
	if typ == nil {
		if obj.unknown || obj.global {
			return domainTokenValue(domainTokenUnknown)
		}
		return domainBottomValue()
	}
	if obj.unknown || obj.global {
		return e.domainMaterializedValue(typ, cell)
	}
	return domainBottomValue()
}

// domainInitialProv is the provenance an object holds before any
// write the analysis saw, for a path join, as
// domainInitialCellValue says of a cell.
func (e *fixpointEngine) domainInitialProv(obj int) domainProv {
	object := e.objects[obj]
	if object.unknown || object.global {
		return object.defaultProv
	}
	return 0
}
