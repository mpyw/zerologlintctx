// Must-write facts: the write a place is known to have had, and
// the alias that names the place a stored value was read from.

package domain

import (
	"sort"
	"strconv"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// MustAlias is one place alias: the identity of the choice
// the place holds, and the cells whose write may change
// which choice that is — the cells of the place itself and
// of the place the value was read from.
type MustAlias struct {
	//declscope:shared // joined by state
	identity string
	//declscope:shared // joined by state
	cells []Cell
}

// Equal reports whether two aliases name one choice and are
// dropped by writes to the same cells.
func (a MustAlias) Equal(b MustAlias) bool {
	if a.identity != b.identity || len(a.cells) != len(b.cells) {
		return false
	}
	for i, cell := range a.cells {
		if b.cells[i] != cell {
			return false
		}
	}
	return true
}

// MustResolve is identity resolved through the place
// aliases of s.
func (s *State) MustResolve(identity string) string {
	if len(s.MustAlias) == 0 {
		return identity
	}
	var seen map[string]bool
	for {
		if seen[identity] {
			return identity
		}
		if seen == nil {
			seen = make(map[string]bool)
		}
		seen[identity] = true
		if next, ok := s.MustAlias[identity]; ok && next.identity != identity {
			identity = next.identity
			continue
		}
		// A place alias substitutes as a prefix: a field
		// load through a copy of a struct is a field load
		// through the struct it was copied from. The place
		// ends where a field or index step begins, so the
		// prefixes to try are the identity cut at each such
		// step, longest first: the most specific place that
		// holds an alias is the copy the load went through.
		substituted := false
		for i := len(identity) - 1; i > 0; i-- {
			if identity[i] != '.' && identity[i] != '[' {
				continue
			}
			if alias, ok := s.MustAlias[identity[:i]]; ok {
				identity = alias.identity + identity[i:]
				substituted = true
				break
			}
		}
		if !substituted {
			return identity
		}
	}
}

// SetMustAlias records that the place loadIdentity holds
// the choice identity names, until a write to one of cells.
func (s *State) SetMustAlias(loadIdentity, identity string, cells []Cell) {
	if loadIdentity == "" || identity == "" {
		return
	}
	if loadIdentity == identity {
		if _, ok := s.MustAlias[loadIdentity]; !ok {
			return
		}
		s.mustCopy()
		delete(s.MustAlias, loadIdentity)
		return
	}
	alias := MustAlias{identity: identity, cells: mustSortCells(cells)}
	if s.MustAlias[loadIdentity].Equal(alias) {
		return
	}
	s.mustCopy()
	if s.MustAlias == nil {
		s.MustAlias = make(map[string]MustAlias)
	}
	s.MustAlias[loadIdentity] = alias
}

// mustSortCells is cells sorted and deduplicated, as a fact or
// an alias keeps them.
//
//declscope:shared // the state join sorts alias cells
func mustSortCells(cells []Cell) []Cell {
	out := append([]Cell(nil), cells...)
	sort.Slice(out, func(i, j int) bool {
		if out[i].Obj != out[j].Obj {
			return out[i].Obj < out[j].Obj
		}
		return out[i].Path < out[j].Path
	})
	kept := out[:0]
	for _, cell := range out {
		if len(kept) == 0 || kept[len(kept)-1] != cell {
			kept = append(kept, cell)
		}
	}
	return kept
}

// MustCell is one guarded must-write fact for cells: the
// exact cells a store through a token set wrote, and the value
// it stored. A load through the same token set reads val; a
// load through any other set reads the may cells.
type MustCell struct {
	Cells []Cell
	Val   Value
}

// mustKey names a token set and the choice that holds it
// as the guard of a must-write fact, or reports false when the
// set cannot guard one: an empty set, or one naming the
// unknown token, is not a choice a later read can repeat.
// Tokens are sorted, so the key is the set, not the order it
// was built in. The identity is the derivation of the value
// the write went through (transferMustIdentity): two values
// holding the same token set are the same choice only when
// they derive from the same place, as a chain and the Phi it
// was taken from do, and not when each is its own receive or
// call, however alike their tokens are.
func mustKey(val Value, identity string) (string, bool) {
	if len(val.Points.Tokens) == 0 || val.Points.Collapsed || identity == "" {
		return "", false
	}
	var b strings.Builder
	b.WriteString(identity)
	b.WriteByte('|')
	for i, t := range val.Points.Tokens {
		if t == TokenUnknown {
			return "", false
		}
		if i > 0 {
			b.WriteByte(',')
		}
		b.WriteString(strconv.Itoa(int(t)))
	}
	return b.String(), true
}

// mustGuardable reports whether val can guard a fact in
// fn. The identity of the value and the invalidation rules
// carry which concrete instance the fact is about: a read
// through another receive, call or place has another identity,
// and a store of the guarded tokens into a place drops the
// fact. What identity cannot carry is a concurrent write
// between the write and the read, so a concurrent object may
// not guard.
func (e *ObjectTable) mustGuardable(s *State, fn *ssa.Function, val Value) bool {
	for _, t := range val.Points.Tokens {
		if t == TokenNil {
			continue
		}
		if t < 0 || s.Concurrent[int(t)] {
			return false
		}
		obj := e.Objects[t]
		if obj.Kind == ObjectAddr && s.Concurrent[obj.AddrBase] {
			return false
		}
	}
	return true
}

// MustTokens is the token set a must-write key names.
func MustTokens(key string) []Token {
	if i := strings.LastIndex(key, "|"); i >= 0 {
		key = key[i+1:]
	}
	parts := strings.Split(key, ",")
	tokens := make([]Token, 0, len(parts))
	for _, part := range parts {
		if n, err := strconv.Atoi(part); err == nil {
			tokens = append(tokens, Token(n))
		}
	}
	return tokens
}

// MustCellOf is the fact guarded by val, when there is one.
func (s *State) MustCellOf(val Value, identity string) (MustCell, bool) {
	key, ok := mustKey(val, s.MustResolve(identity))
	if !ok {
		return MustCell{}, false
	}
	fact, ok := s.MustCells[key]
	return fact, ok
}

// MustProvOf is the provenance fact guarded by val.
func (s *State) MustProvOf(val Value, identity string) (Prov, bool) {
	key, ok := mustKey(val, s.MustResolve(identity))
	if !ok {
		return 0, false
	}
	prov, ok := s.MustProv[key]
	return prov, ok
}

// SetMustCell records that a store through val wrote cells
// with value stored, replacing any fact the same guard held and
// dropping facts whose cells this store may alias: their guard
// is another choice, and this store may have written the cell
// they read. The new fact itself is exact for its guard even
// when the store weak-wrote the may cells.
func (e *ObjectTable) SetMustCell(s *State, fn *ssa.Function, val Value, identity string, cells []Cell, stored Value) {
	key, ok := mustKey(val, s.MustResolve(identity))
	if !ok || len(cells) == 0 || !e.mustGuardable(s, fn, val) {
		return
	}
	for _, cell := range cells {
		if s.Concurrent[cell.Obj] {
			return
		}
		if e.Objects[cell.Obj].Global && stored.Fresh == FreshOnly {
			// A context in a global is other, not fresh: another
			// goroutine may change it between the store and the
			// load, as docs/REDESIGN.md pins freshness. The fact
			// would make the load fresh alone and report a Ctx
			// call the domain takes as carrying the context.
			return
		}
	}

	s.mustCopy()
	e.DropMustCells(s, cells, key)
	if s.MustCells == nil {
		s.MustCells = make(map[string]MustCell)
	}
	s.MustCells[key] = MustCell{Cells: mustSortCells(cells), Val: stored}
}

// SetMustProv records that an in-place call on val set the
// provenance of its objects to prov, dropping provenance facts
// of may-alias objects: this call may have written the object
// they guard.
func (e *ObjectTable) SetMustProv(s *State, fn *ssa.Function, val Value, identity string, prov Prov) {
	key, ok := mustKey(val, s.MustResolve(identity))
	if !ok || !e.mustGuardable(s, fn, val) {
		return
	}
	var objs []int
	for _, t := range val.Points.Tokens {
		if t >= 0 {
			objs = append(objs, int(t))
		}
	}
	if len(objs) == 0 {
		return
	}
	s.mustCopy()
	e.DropMustProv(s, objs, key)
	if s.MustProv == nil {
		s.MustProv = make(map[string]Prov)
	}
	s.MustProv[key] = prov
}

// DropMustCells drops the cell facts a write to cells may
// reach, keeping the fact guarded by keep. A write may reach a
// fact when a cell it writes may alias a cell of the fact: the
// same path in objects of one type, at least one of unknown
// class, or the same cell.
func (e *ObjectTable) DropMustCells(s *State, cells []Cell, keep string) {
	if len(s.MustCells) == 0 || len(cells) == 0 {
		return
	}
	for key, fact := range s.MustCells {
		if key == keep {
			continue
		}
		for _, written := range cells {
			drop := false
			for _, cell := range fact.Cells {
				if e.cellsMayAlias(written, cell) {
					drop = true
					break
				}
			}
			if drop {
				s.mustCopy()
				delete(s.MustCells, key)
				break
			}
		}
	}
}

// DropMustAliases drops the place aliases a write to cells
// may reach, as DropMustCells drops the facts: after it, the
// place an alias names, or the place its value was read
// from, may hold another choice than the alias says.
func (e *ObjectTable) DropMustAliases(s *State, cells []Cell) {
	if len(s.MustAlias) == 0 || len(cells) == 0 {
		return
	}
	for key, alias := range s.MustAlias {
		drop := false
		for _, written := range cells {
			for _, cell := range alias.cells {
				if e.cellsMayAlias(written, cell) {
					drop = true
					break
				}
			}
			if drop {
				break
			}
		}
		if drop {
			s.mustCopy()
			delete(s.MustAlias, key)
		}
	}
}

// DropMustProv drops the provenance facts a write to objs
// may reach, keeping the fact guarded by keep: a fact whose
// guard names a may-alias object of a written one.
func (e *ObjectTable) DropMustProv(s *State, objs []int, keep string) {
	if len(s.MustProv) == 0 || len(objs) == 0 {
		return
	}
	for key := range s.MustProv {
		if key == keep {
			continue
		}
		drop := false
		for _, t := range MustTokens(key) {
			if t < 0 {
				continue
			}
			for _, obj := range objs {
				if e.objectsMayAlias(int(t), obj) {
					drop = true
				}
			}
		}
		if drop {
			s.mustCopy()
			delete(s.MustProv, key)
		}
	}
}

// DropMustByValue drops the facts guarded by a token the
// value val holds. Storing val somewhere makes that choice
// readable through another place, and a later read through the
// same token set may be a different concrete instance than the
// one the fact was made on — a second pointer received from a
// channel holds the same site tokens as the first.
func (s *State) DropMustByValue(val Value) {
	if len(val.Points.Tokens) == 0 {
		return
	}
	holds := func(key string) bool {
		for _, t := range MustTokens(key) {
			if val.HasToken(t) {
				return true
			}
		}
		return false
	}
	for key := range s.MustCells {
		if holds(key) {
			s.mustCopy()
			delete(s.MustCells, key)
		}
	}
	for key := range s.MustProv {
		if holds(key) {
			s.mustCopy()
			delete(s.MustProv, key)
		}
	}
	for _, f := range val.Fields {
		s.DropMustByValue(*f)
	}
}

// ClearMust drops every must-write fact. Havoc and a
// summary application call it before installing the facts they
// themselves establish: what they may write is not bounded by
// the cells they name.
func (s *State) ClearMust() {
	s.MustCells = nil
	s.MustProv = nil
	s.MustAlias = nil
	s.MustID = weakNextID.Add(1)
	s.MustShared = false
}

// mustCopy copies the must-write layer of s for writing,
// when it is shared with a Clone.
//
//declscope:shared // cloned and joined by state
func (s *State) mustCopy() {
	if !s.MustShared {
		return
	}
	mustCells := make(map[string]MustCell, len(s.MustCells))
	for key, fact := range s.MustCells {
		mustCells[key] = fact
	}
	mustProv := make(map[string]Prov, len(s.MustProv))
	for key, prov := range s.MustProv {
		mustProv[key] = prov
	}
	mustAlias := make(map[string]MustAlias, len(s.MustAlias))
	for key, alias := range s.MustAlias {
		mustAlias[key] = alias
	}
	s.MustCells, s.MustProv, s.MustAlias = mustCells, mustProv, mustAlias
	s.MustShared = false
	s.MustID = weakNextID.Add(1)
}
