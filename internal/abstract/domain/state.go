// The abstract state and its join.
package domain

import (
	"go/constant"

	"golang.org/x/tools/go/ssa"
)

// DeferredAction is a call registered by a defer statement,
// held in the state and applied at each return after it. The
// domain does not know what a call is; the transfer layer
// implements it, and the state only clones and joins it.
type DeferredAction interface {
	Clone() DeferredAction
	JoinInto(DeferredAction) bool
}

// State is the abstract state at a program point.
type State struct {
	Bottom     bool
	Vals       map[ssa.Value]Value
	Cells      map[Cell]Value
	Prov       map[int]Prov
	Concurrent map[int]bool // objects a goroutine or escaping closure may write
	Deferred   map[ssa.Instruction]DeferredAction
	// WeakCells is the weak writes to cells, by key and writer.
	WeakCells map[WeakKey]*WeakCellWriters
	// WeakProv is the weak provenance writes, by object type and
	// writer.
	WeakProv map[string]*WeakProvWriters
	// WeakID identifies the weak layer, shared between clones
	// until a write copies the map it writes: the cell writes
	// and the provenance writes copy separately, so a write of
	// one kind does not copy the key map of the other.
	WeakID int64
	//declscope:shared // owned by the weak layer
	weakCellsShared bool
	//declscope:shared // owned by the weak layer
	weakProvShared bool
	// mustCells and mustProv are the guarded must-write facts:
	// what a store or an in-place call through one token set
	// wrote, read back only through the same token set. The
	// may cells and provenances above are unchanged; a fact is
	// dropped by any may-write that may reach it, and facts
	// intersect where paths join.
	MustCells map[string]MustCell
	MustProv  map[string]Prov
	// mustAlias names the choice a place holds: a store of a
	// value into a place aliases the place's load identity to
	// the value's identity, so a chain taken from a variable
	// and the variable itself guard one fact. It intersects
	// at joins and clears with the facts, and a write to a
	// cell it names drops it: the place, or the place the
	// value was read from, may hold another choice after it.
	MustAlias map[string]MustAlias
	// mustID identifies the must-write layer, shared between
	// clones until a write copies it (mustShared), as the weak
	// layer is: a state Clone or a join of states holding one
	// layer does not copy or re-intersect every fact and alias
	// the layer holds.
	MustID     int64
	MustShared bool
}

// BottomState is the state no run reaches.
func BottomState() *State {
	return &State{Bottom: true}
}

// NewState is an empty reachable state.
func NewState() *State {
	return &State{
		Vals:       make(map[ssa.Value]Value),
		Cells:      make(map[Cell]Value),
		Prov:       make(map[int]Prov),
		Concurrent: make(map[int]bool),
		Deferred:   make(map[ssa.Instruction]DeferredAction),
		WeakCells:  make(map[WeakKey]*WeakCellWriters),
		WeakProv:   make(map[string]*WeakProvWriters),
		MustCells:  make(map[string]MustCell),
		MustProv:   make(map[string]Prov),
		MustAlias:  make(map[string]MustAlias),
		WeakID:     weakNextID.Add(1),
		MustID:     weakNextID.Add(1),
	}
}

// Clone returns a copy of s. The values are copied by struct; a
// join copies a token slice or field map before it grows either.
func (s *State) Clone() *State {
	if s.Bottom {
		return BottomState()
	}
	out := &State{
		Vals:       make(map[ssa.Value]Value, len(s.Vals)),
		Cells:      make(map[Cell]Value, len(s.Cells)),
		Prov:       make(map[int]Prov, len(s.Prov)),
		Concurrent: make(map[int]bool, len(s.Concurrent)),
		Deferred:   make(map[ssa.Instruction]DeferredAction, len(s.Deferred)),
	}
	for v, val := range s.Vals {
		out.Vals[v] = val
	}
	for c, val := range s.Cells {
		out.Cells[c] = val
	}
	for o, p := range s.Prov {
		out.Prov[o] = p
	}
	for o := range s.Concurrent {
		out.Concurrent[o] = true
	}
	for instr, d := range s.Deferred {
		out.Deferred[instr] = d.Clone()
	}
	out.MustCells, out.MustProv, out.MustAlias = s.MustCells, s.MustProv, s.MustAlias
	out.MustID = s.MustID
	out.MustShared = true
	s.MustShared = true
	out.ShareWeakLayer(s)
	return out
}

// JoinInto joins o into s, in place, and reports whether s changed.
// A path join is the merge of two paths: a cell or provenance
// present on one side and absent on the other joins its initial
// value there, when the object is unknown or global — a store or
// a Ctx call on one branch only does not erase what the cell held
// on the other. A site object keeps what the side that made it
// gives it: its absence is the path, or the iteration, where it
// was not made yet, and the Phi that reads it holds nil there. An entry join is accumulation over calls, not a path
// merge, and joins no initial value: a cell absent from one call
// is one that call cannot reach.
func (s *State) JoinInto(e *ObjectTable, o *State, pathJoin bool) bool {
	return s.JoinIntoMust(e, o, pathJoin, true)
}

// JoinIntoMust is JoinInto, with mustIntersect saying whether
// must-write facts intersect. They do at a path join and an entry
// accumulation over calls. They do not when the global state joins
// an entry: that join is not another path or call, and clearing
// the facts there made a global field stored before an IIFE report
// inside it, however the entry had carried the fact in.
func (s *State) JoinIntoMust(e *ObjectTable, o *State, pathJoin, mustIntersect bool) bool {
	if o.Bottom {
		return false
	}
	if s.Bottom {
		*s = *o.Clone()
		return true
	}
	changed := false
	for v, val := range o.Vals {
		if cur, ok := s.Vals[v]; ok {
			joined := cur
			if joined.JoinInto(val) {
				s.Vals[v] = joined
				changed = true
			}
		} else {
			s.Vals[v] = val
			changed = true
		}
	}
	for c, val := range o.Cells {
		if cur, ok := s.Cells[c]; ok {
			joined := cur
			if joined.JoinInto(val) {
				s.Cells[c] = joined
				changed = true
			}
		} else {
			joined := val
			if pathJoin && e.Objects[c.Obj].MayAliasClass() {
				// Only an unknown or global cell has an
				// initial value to join; a site cell's is
				// bottom, as InitialCellValue says.
				joined.JoinInto(e.InitialCellValue(c))
			}
			s.Cells[c] = joined
			changed = true
		}
	}
	if pathJoin {
		for c, val := range s.Cells {
			if !e.Objects[c.Obj].MayAliasClass() {
				continue
			}
			if _, ok := o.Cells[c]; !ok {
				joined := val
				if joined.JoinInto(e.InitialCellValue(c)) {
					s.Cells[c] = joined
					changed = true
				}
			}
		}
	}
	for obj, p := range o.Prov {
		if _, ok := s.Prov[obj]; !ok && pathJoin {
			p |= e.unknownInitialProv(obj)
		}
		if s.Prov[obj]|p != s.Prov[obj] {
			s.Prov[obj] |= p
			changed = true
		}
	}
	if pathJoin {
		for obj, p := range s.Prov {
			if !e.Objects[obj].MayAliasClass() {
				continue
			}
			if _, ok := o.Prov[obj]; !ok {
				if joined := p | e.unknownInitialProv(obj); joined != p {
					s.Prov[obj] = joined
					changed = true
				}
			}
		}
	}
	for obj := range o.Concurrent {
		if !s.Concurrent[obj] {
			s.Concurrent[obj] = true
			changed = true
		}
	}
	for instr, d := range o.Deferred {
		if cur, ok := s.Deferred[instr]; ok {
			if cur.JoinInto(d) {
				changed = true
			}
		} else {
			s.Deferred[instr] = d.Clone()
			changed = true
		}
	}
	// Must-write facts intersect: a fact only one side holds is
	// not a fact of the join, and where both sides wrote, the
	// value or provenance is their join. This is the same for
	// a path join and an entry accumulation over calls.
	if mustIntersect && (s.MustID == 0 || s.MustID != o.MustID) {
		for key, fact := range s.MustCells {
			other, ok := o.MustCells[key]
			if !ok {
				s.mustCopy()
				delete(s.MustCells, key)
				changed = true
				continue
			}
			joined := fact.Val
			if joined.JoinInto(other.Val) {
				fact.Val = joined
				s.mustCopy()
				s.MustCells[key] = fact
				changed = true
			}
		}
		for key, prov := range s.MustProv {
			other, ok := o.MustProv[key]
			if !ok {
				s.mustCopy()
				delete(s.MustProv, key)
				changed = true
				continue
			}
			if prov|other != prov {
				s.mustCopy()
				s.MustProv[key] = prov | other
				changed = true
			}
		}
		for key, alias := range s.MustAlias {
			other, ok := o.MustAlias[key]
			if !ok || other.identity != alias.identity {
				s.mustCopy()
				delete(s.MustAlias, key)
				changed = true
				continue
			}
			// The alias is dropped by a write to a cell
			// either side names.
			joined := MustAlias{identity: alias.identity,
				cells: mustSortCells(append(alias.cells, other.cells...))}
			if !joined.Equal(alias) {
				s.mustCopy()
				s.MustAlias[key] = joined
				changed = true
			}
		}
	}
	if s.WeakID != 0 && s.WeakID == o.WeakID {
		return changed
	}
	if len(s.WeakCells) == 0 && len(s.WeakProv) == 0 &&
		(len(o.WeakCells) > 0 || len(o.WeakProv) > 0) {
		s.ShareWeakLayer(o)
		return true
	}
	for key, writers := range o.WeakCells {
		if s.WeakCells[key] == writers {
			// The same writers, held by both layers: joining
			// them again changes nothing.
			continue
		}
		for writer, val := range writers.Writers {
			if s.WeakCellWrite(key, writer, val) {
				changed = true
			}
		}
	}
	for typeKey, writers := range o.WeakProv {
		if s.WeakProv[typeKey] == writers {
			continue
		}
		for writer, prov := range writers.Writers {
			if s.WeakProvWrite(typeKey, writer, prov) {
				changed = true
			}
		}
	}
	return changed
}

// Equal reports whether joining o into s changes nothing and
// the two hold the same keys: the summary accumulation asks it
// of the old summary and the accumulated one, where the
// accumulated is the join of the two, so no change is the
// summary having settled. It reads the parts directly; cloning
// s to join o into the copy copies every map of the state to
// answer a question about subsets.
func (s *State) Equal(e *ObjectTable, o *State) bool {
	if s.Bottom || o.Bottom {
		return s.Bottom == o.Bottom
	}
	if len(s.Vals) != len(o.Vals) || len(s.Cells) != len(o.Cells) ||
		len(s.Prov) != len(o.Prov) || len(s.WeakCells) != len(o.WeakCells) ||
		len(s.WeakProv) != len(o.WeakProv) || len(s.MustCells) != len(o.MustCells) ||
		len(s.MustProv) != len(o.MustProv) || len(s.MustAlias) != len(o.MustAlias) {
		return false
	}
	for v, val := range o.Vals {
		cur, ok := s.Vals[v]
		if !ok {
			return false
		}
		joined := cur
		if joined.JoinInto(val) {
			return false
		}
	}
	for c, val := range o.Cells {
		cur, ok := s.Cells[c]
		if !ok {
			return false
		}
		joined := cur
		if joined.JoinInto(val) {
			return false
		}
	}
	for obj, p := range o.Prov {
		if s.Prov[obj]|p != s.Prov[obj] {
			return false
		}
	}
	for obj := range o.Concurrent {
		if !s.Concurrent[obj] {
			return false
		}
	}
	for instr, d := range o.Deferred {
		cur, ok := s.Deferred[instr]
		if !ok || cur.Clone().JoinInto(d) {
			return false
		}
	}
	// Must-write facts intersect at a join: a fact of s that o
	// does not hold, or holds with a larger value, changes s.
	for key, fact := range s.MustCells {
		other, ok := o.MustCells[key]
		if !ok {
			return false
		}
		joined := fact.Val
		if joined.JoinInto(other.Val) {
			return false
		}
	}
	for key, prov := range s.MustProv {
		if other, ok := o.MustProv[key]; !ok || prov|other != prov {
			return false
		}
	}
	for key, alias := range s.MustAlias {
		if !o.MustAlias[key].Equal(alias) {
			return false
		}
	}
	if s.WeakID != 0 && s.WeakID == o.WeakID {
		return true
	}
	for key, writers := range o.WeakCells {
		if s.WeakCells[key] == writers {
			continue
		}
		for writer, val := range writers.Writers {
			var cur Value
			if held := s.WeakCells[key]; held != nil {
				var ok bool
				if cur, ok = held.Writers[writer]; !ok {
					return false
				}
			} else {
				return false
			}
			joined := cur
			if joined.JoinInto(val) {
				return false
			}
		}
	}
	for typeKey, writers := range o.WeakProv {
		if s.WeakProv[typeKey] == writers {
			continue
		}
		for writer, prov := range writers.Writers {
			held := s.WeakProv[typeKey]
			if held == nil || held.Writers[writer]|prov != held.Writers[writer] {
				return false
			}
		}
	}
	return true
}

// ConstBool is the value of cond when it is a constant, or a
// comparison of two constants.
func (s *State) ConstBool(cond ssa.Value) (bool, bool) {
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
		if val, ok := s.Vals[cond]; ok && val.Constant != nil {
			return val.Constant.Str == "true", true
		}
	}
	return false, false
}
