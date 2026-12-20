// The abstract state, its weak layer and its join.
//
//declscope:namespace domain
package domain

import (
	"sort"
	"strconv"
	"strings"
	"sync/atomic"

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
	WeakID          int64
	weakCellsShared bool
	weakProvShared  bool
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

// MustAlias is one place alias: the identity of the choice
// the place holds, and the cells whose write may change
// which choice that is — the cells of the place itself and
// of the place the value was read from.
type MustAlias struct {
	identity string
	cells    []Cell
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
	alias := MustAlias{identity: identity, cells: sortCells(cells)}
	if s.MustAlias[loadIdentity].Equal(alias) {
		return
	}
	s.mustCopy()
	if s.MustAlias == nil {
		s.MustAlias = make(map[string]MustAlias)
	}
	s.MustAlias[loadIdentity] = alias
}

// sortCells is cells sorted and deduplicated, as a fact or
// an alias keeps them.
func sortCells(cells []Cell) []Cell {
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
func (e *Table) mustGuardable(s *State, fn *ssa.Function, val Value) bool {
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
func (e *Table) SetMustCell(s *State, fn *ssa.Function, val Value, identity string, cells []Cell, stored Value) {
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
	s.MustCells[key] = MustCell{Cells: sortCells(cells), Val: stored}
}

// SetMustProv records that an in-place call on val set the
// provenance of its objects to prov, dropping provenance facts
// of may-alias objects: this call may have written the object
// they guard.
func (e *Table) SetMustProv(s *State, fn *ssa.Function, val Value, identity string, prov Prov) {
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
func (e *Table) DropMustCells(s *State, cells []Cell, keep string) {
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
func (e *Table) DropMustAliases(s *State, cells []Cell) {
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

// summaryPath reports whether path ends in a summary
// element selection.
func summaryPath(path string) bool {
	return path == "*" || strings.HasSuffix(path, ".*")
}

// cellsMayAlias reports whether a write to a may reach b.
func (e *Table) cellsMayAlias(a, b Cell) bool {
	if a == b {
		return true
	}
	if a.Obj == b.Obj && (a.Path == "" || b.Path == "" ||
		strings.HasPrefix(a.Path, b.Path+".") ||
		strings.HasPrefix(b.Path, a.Path+".")) {
		// A composite cell and a cell of its field are the
		// same storage read at two shapes: a store to the
		// field makes a fact about the composite stale, and
		// a store of the composite makes a fact about the
		// field stale.
		return true
	}
	if a.Obj == b.Obj && (summaryPath(a.Path) || summaryPath(b.Path)) {
		// A summary element cell and a constant-index cell
		// of the same object may be the same element.
		return true
	}
	if a.Path != b.Path {
		return false
	}
	ao, bo := e.Objects[a.Obj], e.Objects[b.Obj]
	return ao.TypeKey == bo.TypeKey &&
		(ao.MayAliasClass() || bo.MayAliasClass())
}

// DropMustProv drops the provenance facts a write to objs
// may reach, keeping the fact guarded by keep: a fact whose
// guard names a may-alias object of a written one.
func (e *Table) DropMustProv(s *State, objs []int, keep string) {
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

// objectsMayAlias reports whether a provenance write to b
// may reach a: the same object, or objects of one type at least
// one of which is of unknown class.
func (e *Table) objectsMayAlias(a, b int) bool {
	if a == b {
		return true
	}
	ao, bo := e.Objects[a], e.Objects[b]
	return ao.TypeKey == bo.TypeKey &&
		(ao.MayAliasClass() || bo.MayAliasClass())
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

// weakNextID is the next weak layer identity.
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
func (s *State) JoinInto(e *Table, o *State, pathJoin bool) bool {
	return s.JoinIntoMust(e, o, pathJoin, true)
}

// JoinIntoMust is JoinInto, with mustIntersect saying whether
// must-write facts intersect. They do at a path join and an entry
// accumulation over calls. They do not when the global state joins
// an entry: that join is not another path or call, and clearing
// the facts there made a global field stored before an IIFE report
// inside it, however the entry had carried the fact in.
func (s *State) JoinIntoMust(e *Table, o *State, pathJoin, mustIntersect bool) bool {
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
			p |= e.initialProv(obj)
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
				if joined := p | e.initialProv(obj); joined != p {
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
				cells: sortCells(append(alias.cells, other.cells...))}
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
func (s *State) Equal(e *Table, o *State) bool {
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

// ProvOf is the provenance of obj in s: its own, or its
// default, joined with the weak provenance writes of its type by
// every writer but itself, a known-site writer counting only when
// obj is of unknown class. That join is the may-alias fan-out of
// an in-place write, read where the provenance is read.
func (e *Table) ProvOf(s *State, obj int) Prov {
	prov := e.Objects[obj].DefaultProv
	if p, ok := s.Prov[obj]; ok && p != 0 {
		prov = p
	}
	var weakProv map[int]Prov
	if writers := s.WeakProv[e.Objects[obj].TypeKey]; writers != nil {
		weakProv = writers.Writers
	}
	for writer, written := range weakProv {
		if writer == obj {
			continue
		}
		if !e.Objects[writer].MayAliasClass() &&
			!e.Objects[obj].MayAliasClass() {
			continue
		}
		prov |= written
	}
	return prov
}

// OwnProvOf is the provenance of obj in s Without the weak
// writes of its aliases: what a strong update replaces, keeping
// what it keeps of the object's own state.
func (e *Table) OwnProvOf(s *State, obj int) Prov {
	if p, ok := s.Prov[obj]; ok && p != 0 {
		return p
	}
	return e.Objects[obj].DefaultProv
}

// InitialCellValue is what a cell holds before any store the
// analysis saw, for a path join: an unknown value for an unknown
// or global object, and bottom for a site, whose absence on a
// path is the path where it was not made.
func (e *Table) InitialCellValue(cell Cell) Value {
	if v, ok := e.initialCells[cell]; ok {
		return v
	}
	v := e.initialCellValueUncached(cell)
	if e.CellTypes[cell] == nil {
		// The cell's type is not recorded yet; what it holds
		// is asked again once a store or load names it.
		return v
	}
	if e.initialCells == nil {
		e.initialCells = make(map[Cell]Value)
	}
	e.initialCells[cell] = v
	return v
}

func (e *Table) initialCellValueUncached(cell Cell) Value {
	obj := e.Objects[cell.Obj]
	typ := e.CellTypes[cell]
	if typ == nil {
		if obj.Unknown || obj.Global {
			return TokenValue(TokenUnknown)
		}
		return BottomValue()
	}
	if obj.Unknown || obj.Global {
		return e.MaterializedValue(typ, cell)
	}
	return BottomValue()
}

// initialProv is the provenance an object holds before any
// write the analysis saw, for a path join, as
// InitialCellValue says of a cell.
func (e *Table) initialProv(obj int) Prov {
	object := e.Objects[obj]
	if object.Unknown || object.Global {
		return object.DefaultProv
	}
	return 0
}
