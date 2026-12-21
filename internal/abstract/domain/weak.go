// The weak-write layer: writes through may-alias cells and
// provenances, joined rather than replaced.

package domain

import (
	"sync/atomic"
)

// weakNextID is the next weak layer identity.
//
//declscope:shared // the state clone takes a fresh weak identity
var weakNextID atomic.Int64

// WeakCellWriters is the weak cell writes of one key, by writer
// object. Owner is the weak layer identity that may write Writers
// in place: a state whose layer identity is not the owner copies
// the writers before writing, so a writers map shared with a
// Clone is never mutated under it, and a write to a key the state
// already owns copies nothing. Two states holding the same
// WeakCellWriters hold the same writes, which a join reads by
// identity instead of joining every writer again.
type WeakCellWriters struct {
	owner   int64
	Writers map[int]Value
}

// WeakProvWriters is WeakCellWriters for provenance.
type WeakProvWriters struct {
	owner   int64
	Writers map[int]Prov
}

// ShareWeakLayer makes the weak layer of s the weak layer of o,
// shared between the two until either writes: the write copies
// the map it writes first. A creation state, a return state and
// a call's entry keep the layer this way, so keeping one does
// not copy every weak write the state holds.
func (s *State) ShareWeakLayer(o *State) {
	s.WeakCells, s.WeakProv = o.WeakCells, o.WeakProv
	s.WeakID = o.WeakID
	s.weakCellsShared, s.weakProvShared = true, true
	o.weakCellsShared, o.weakProvShared = true, true
}

// weakCellsCopy copies the weak cell writes of s for writing,
// when they are shared with a Clone. The copy is shallow: the
// writers of a key are copied by the write that changes that
// key, under the owner discipline of WeakCellWriters, so a write
// copies the key map and one writers map, not every weak write
// the state holds. The new layer identity is what makes the
// writers it inherited another layer's, to copy before writing.
func (s *State) weakCellsCopy() {
	if !s.weakCellsShared {
		return
	}
	weakCells := make(map[WeakKey]*WeakCellWriters, len(s.WeakCells))
	for key, writers := range s.WeakCells {
		weakCells[key] = writers
	}
	s.WeakCells = weakCells
	s.weakCellsShared = false
	s.WeakID = weakNextID.Add(1)
}

// weakProvCopy is weakCellsCopy for provenance.
func (s *State) weakProvCopy() {
	if !s.weakProvShared {
		return
	}
	weakProv := make(map[string]*WeakProvWriters, len(s.WeakProv))
	for typeKey, writers := range s.WeakProv {
		weakProv[typeKey] = writers
	}
	s.WeakProv = weakProv
	s.weakProvShared = false
	s.WeakID = weakNextID.Add(1)
}

// weakCellWriters is the writers map of key, the state's own to
// write: copied first when another layer owns it.
func (s *State) weakCellWriters(key WeakKey) map[int]Value {
	if writers := s.WeakCells[key]; writers != nil && writers.owner == s.WeakID {
		return writers.Writers
	}
	var copied map[int]Value
	if writers := s.WeakCells[key]; writers != nil {
		copied = make(map[int]Value, len(writers.Writers)+1)
		for writer, val := range writers.Writers {
			copied[writer] = val
		}
	} else {
		copied = make(map[int]Value, 1)
	}
	s.WeakCells[key] = &WeakCellWriters{owner: s.WeakID, Writers: copied}
	return copied
}

// weakProvWriters is weakCellWriters for provenance.
func (s *State) weakProvWriters(typeKey string) map[int]Prov {
	if writers := s.WeakProv[typeKey]; writers != nil && writers.owner == s.WeakID {
		return writers.Writers
	}
	var copied map[int]Prov
	if writers := s.WeakProv[typeKey]; writers != nil {
		copied = make(map[int]Prov, len(writers.Writers)+1)
		for writer, prov := range writers.Writers {
			copied[writer] = prov
		}
	} else {
		copied = make(map[int]Prov, 1)
	}
	s.WeakProv[typeKey] = &WeakProvWriters{owner: s.WeakID, Writers: copied}
	return copied
}

// WeakCellWrite weak-writes val into the cells key names, by
// writer, and reports whether the state changed.
func (s *State) WeakCellWrite(key WeakKey, writer int, val Value) bool {
	if writers := s.WeakCells[key]; writers != nil {
		if cur, ok := writers.Writers[writer]; ok {
			joined := cur
			if !joined.JoinInto(val) {
				return false
			}
			s.weakCellsCopy()
			if s.WeakCells == nil {
				s.WeakCells = make(map[WeakKey]*WeakCellWriters)
			}
			s.weakCellWriters(key)[writer] = joined
			return true
		}
	}
	s.weakCellsCopy()
	if s.WeakCells == nil {
		s.WeakCells = make(map[WeakKey]*WeakCellWriters)
	}
	s.weakCellWriters(key)[writer] = val
	return true
}

// WeakProvWrite weak-writes prov into the provenance of the
// objects of typeKey, by writer, and reports whether the state
// changed.
func (s *State) WeakProvWrite(typeKey string, writer int, prov Prov) bool {
	if prov == 0 {
		return false
	}
	if writers := s.WeakProv[typeKey]; writers != nil {
		if cur, ok := writers.Writers[writer]; ok && cur|prov == cur {
			return false
		}
	}
	s.weakProvCopy()
	if s.WeakProv == nil {
		s.WeakProv = make(map[string]*WeakProvWriters)
	}
	s.weakProvWriters(typeKey)[writer] |= prov
	return true
}
