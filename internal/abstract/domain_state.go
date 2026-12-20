// The abstract state, its weak layer and its join.
//
//declscope:namespace domain
package abstract

import (
	"sort"
	"strconv"
	"strings"
	"sync/atomic"

	"golang.org/x/tools/go/ssa"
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
	// mustCells and mustProv are the guarded must-write facts:
	// what a store or an in-place call through one token set
	// wrote, read back only through the same token set. The
	// may cells and provenances above are unchanged; a fact is
	// dropped by any may-write that may reach it, and facts
	// intersect where paths join.
	mustCells map[string]domainMustCell
	mustProv  map[string]domainProv
	// mustAlias names the choice a place holds: a store of a
	// value into a place aliases the place's load identity to
	// the value's identity, so a chain taken from a variable
	// and the variable itself guard one fact. It intersects
	// at joins and clears with the facts.
	mustAlias map[string]string
	// mustID identifies the must-write layer, shared between
	// clones until a write copies it (mustShared), as the weak
	// layer is: a state clone or a join of states holding one
	// layer does not copy or re-intersect every fact and alias
	// the layer holds.
	mustID     int64
	mustShared bool
}

// domainMustResolve is identity resolved through the place
// aliases of s.
//
//declscope:shared // the abstract domain, read by every other stage
func (s *domainState) domainMustResolve(identity string) string {
	if len(s.mustAlias) == 0 {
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
		if next, ok := s.mustAlias[identity]; ok && next != identity {
			identity = next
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
			if alias, ok := s.mustAlias[identity[:i]]; ok {
				identity = alias + identity[i:]
				substituted = true
				break
			}
		}
		if !substituted {
			return identity
		}
	}
}

// domainSetMustAlias records that the place loadIdentity holds
// the choice identity names.
//
//declscope:shared // the abstract domain, read by every other stage
func (s *domainState) domainSetMustAlias(loadIdentity, identity string) {
	if loadIdentity == "" || identity == "" {
		return
	}
	if loadIdentity == identity {
		if _, ok := s.mustAlias[loadIdentity]; !ok {
			return
		}
		s.domainMustCopy()
		delete(s.mustAlias, loadIdentity)
		return
	}
	if s.mustAlias[loadIdentity] == identity {
		return
	}
	s.domainMustCopy()
	if s.mustAlias == nil {
		s.mustAlias = make(map[string]string)
	}
	s.mustAlias[loadIdentity] = identity
}

// domainMustCell is one guarded must-write fact for cells: the
// exact cells a store through a token set wrote, and the value
// it stored. A load through the same token set reads val; a
// load through any other set reads the may cells.
//
//declscope:shared // the abstract domain, read by every other stage
type domainMustCell struct {
	cells []domainCell
	val   domainValue
}

// domainMustKey names a token set and the choice that holds it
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
func domainMustKey(val domainValue, identity string) (string, bool) {
	if len(val.points.tokens) == 0 || val.points.collapsed || identity == "" {
		return "", false
	}
	var b strings.Builder
	b.WriteString(identity)
	b.WriteByte('|')
	for i, t := range val.points.tokens {
		if t == domainTokenUnknown {
			return "", false
		}
		if i > 0 {
			b.WriteByte(',')
		}
		b.WriteString(strconv.Itoa(int(t)))
	}
	return b.String(), true
}

// domainMustGuardable reports whether val can guard a fact in
// fn. The identity of the value and the invalidation rules
// carry which concrete instance the fact is about: a read
// through another receive, call or place has another identity,
// and a store of the guarded tokens into a place drops the
// fact. What identity cannot carry is a concurrent write
// between the write and the read, so a concurrent object may
// not guard.
func (e *fixpointEngine) domainMustGuardable(s *domainState, fn *ssa.Function, val domainValue) bool {
	for _, t := range val.points.tokens {
		if t == domainTokenNil {
			continue
		}
		if t < 0 || s.concurrent[int(t)] {
			return false
		}
		obj := e.objects[t]
		if obj.kind == domainObjectAddr && s.concurrent[obj.addrBase] {
			return false
		}
	}
	return true
}

// domainMustTokens is the token set a must-write key names.
//
//declscope:shared // the abstract domain, read by every other stage
func domainMustTokens(key string) []domainToken {
	if i := strings.LastIndex(key, "|"); i >= 0 {
		key = key[i+1:]
	}
	parts := strings.Split(key, ",")
	tokens := make([]domainToken, 0, len(parts))
	for _, part := range parts {
		if n, err := strconv.Atoi(part); err == nil {
			tokens = append(tokens, domainToken(n))
		}
	}
	return tokens
}

// domainMustCellOf is the fact guarded by val, when there is one.
//
//declscope:shared // the abstract domain, read by every other stage
func (s *domainState) domainMustCellOf(val domainValue, identity string) (domainMustCell, bool) {
	key, ok := domainMustKey(val, s.domainMustResolve(identity))
	if !ok {
		return domainMustCell{}, false
	}
	fact, ok := s.mustCells[key]
	return fact, ok
}

// domainMustProvOf is the provenance fact guarded by val.
//
//declscope:shared // the abstract domain, read by every other stage
func (s *domainState) domainMustProvOf(val domainValue, identity string) (domainProv, bool) {
	key, ok := domainMustKey(val, s.domainMustResolve(identity))
	if !ok {
		return 0, false
	}
	prov, ok := s.mustProv[key]
	return prov, ok
}

// domainSetMustCell records that a store through val wrote cells
// with value stored, replacing any fact the same guard held and
// dropping facts whose cells this store may alias: their guard
// is another choice, and this store may have written the cell
// they read. The new fact itself is exact for its guard even
// when the store weak-wrote the may cells.
//
//declscope:shared // the abstract domain, read by every other stage
func (e *fixpointEngine) domainSetMustCell(s *domainState, fn *ssa.Function, val domainValue, identity string, cells []domainCell, stored domainValue) {
	key, ok := domainMustKey(val, s.domainMustResolve(identity))
	if !ok || len(cells) == 0 || !e.domainMustGuardable(s, fn, val) {
		return
	}
	for _, cell := range cells {
		if s.concurrent[cell.obj] {
			return
		}
		if e.objects[cell.obj].global && stored.fresh == domainFreshOnly {
			// A context in a global is other, not fresh: another
			// goroutine may change it between the store and the
			// load, as docs/REDESIGN.md pins freshness. The fact
			// would make the load fresh alone and report a Ctx
			// call the domain takes as carrying the context.
			return
		}
	}

	s.domainMustCopy()
	e.domainDropMustCells(s, cells, key)
	if s.mustCells == nil {
		s.mustCells = make(map[string]domainMustCell)
	}
	copied := append([]domainCell(nil), cells...)
	sort.Slice(copied, func(i, j int) bool {
		if copied[i].obj != copied[j].obj {
			return copied[i].obj < copied[j].obj
		}
		return copied[i].path < copied[j].path
	})
	s.mustCells[key] = domainMustCell{cells: copied, val: stored}
}

// domainSetMustProv records that an in-place call on val set the
// provenance of its objects to prov, dropping provenance facts
// of may-alias objects: this call may have written the object
// they guard.
//
//declscope:shared // the abstract domain, read by every other stage
func (e *fixpointEngine) domainSetMustProv(s *domainState, fn *ssa.Function, val domainValue, identity string, prov domainProv) {
	key, ok := domainMustKey(val, s.domainMustResolve(identity))
	if !ok || !e.domainMustGuardable(s, fn, val) {
		return
	}
	var objs []int
	for _, t := range val.points.tokens {
		if t >= 0 {
			objs = append(objs, int(t))
		}
	}
	if len(objs) == 0 {
		return
	}
	s.domainMustCopy()
	e.domainDropMustProv(s, objs, key)
	if s.mustProv == nil {
		s.mustProv = make(map[string]domainProv)
	}
	s.mustProv[key] = prov
}

// domainDropMustCells drops the cell facts a write to cells may
// reach, keeping the fact guarded by keep. A write may reach a
// fact when a cell it writes may alias a cell of the fact: the
// same path in objects of one type, at least one of unknown
// class, or the same cell.
//
//declscope:shared // the abstract domain, read by every other stage
func (e *fixpointEngine) domainDropMustCells(s *domainState, cells []domainCell, keep string) {
	if len(s.mustCells) == 0 || len(cells) == 0 {
		return
	}
	for key, fact := range s.mustCells {
		if key == keep {
			continue
		}
		for _, written := range cells {
			drop := false
			for _, cell := range fact.cells {
				if e.domainCellsMayAlias(written, cell) {
					drop = true
					break
				}
			}
			if drop {
				s.domainMustCopy()
				delete(s.mustCells, key)
				break
			}
		}
	}
}

// domainSummaryPath reports whether path ends in a summary
// element selection.
func domainSummaryPath(path string) bool {
	return path == "*" || strings.HasSuffix(path, ".*")
}

// domainCellsMayAlias reports whether a write to a may reach b.
func (e *fixpointEngine) domainCellsMayAlias(a, b domainCell) bool {
	if a == b {
		return true
	}
	if a.obj == b.obj && (a.path == "" || b.path == "" ||
		strings.HasPrefix(a.path, b.path+".") ||
		strings.HasPrefix(b.path, a.path+".")) {
		// A composite cell and a cell of its field are the
		// same storage read at two shapes: a store to the
		// field makes a fact about the composite stale, and
		// a store of the composite makes a fact about the
		// field stale.
		return true
	}
	if a.obj == b.obj && (domainSummaryPath(a.path) || domainSummaryPath(b.path)) {
		// A summary element cell and a constant-index cell
		// of the same object may be the same element.
		return true
	}
	if a.path != b.path {
		return false
	}
	ao, bo := e.objects[a.obj], e.objects[b.obj]
	return ao.typeKey == bo.typeKey &&
		(ao.domainMayAliasClass() || bo.domainMayAliasClass())
}

// domainDropMustProv drops the provenance facts a write to objs
// may reach, keeping the fact guarded by keep: a fact whose
// guard names a may-alias object of a written one.
//
//declscope:shared // the abstract domain, read by every other stage
func (e *fixpointEngine) domainDropMustProv(s *domainState, objs []int, keep string) {
	if len(s.mustProv) == 0 || len(objs) == 0 {
		return
	}
	for key := range s.mustProv {
		if key == keep {
			continue
		}
		drop := false
		for _, t := range domainMustTokens(key) {
			if t < 0 {
				continue
			}
			for _, obj := range objs {
				if e.domainObjectsMayAlias(int(t), obj) {
					drop = true
				}
			}
		}
		if drop {
			s.domainMustCopy()
			delete(s.mustProv, key)
		}
	}
}

// domainObjectsMayAlias reports whether a provenance write to b
// may reach a: the same object, or objects of one type at least
// one of which is of unknown class.
func (e *fixpointEngine) domainObjectsMayAlias(a, b int) bool {
	if a == b {
		return true
	}
	ao, bo := e.objects[a], e.objects[b]
	return ao.typeKey == bo.typeKey &&
		(ao.domainMayAliasClass() || bo.domainMayAliasClass())
}

// domainDropMustByValue drops the facts guarded by a token the
// value val holds. Storing val somewhere makes that choice
// readable through another place, and a later read through the
// same token set may be a different concrete instance than the
// one the fact was made on — a second pointer received from a
// channel holds the same site tokens as the first.
//
//declscope:shared // the abstract domain, read by every other stage
func (s *domainState) domainDropMustByValue(val domainValue) {
	if len(val.points.tokens) == 0 {
		return
	}
	holds := func(key string) bool {
		for _, t := range domainMustTokens(key) {
			if val.hasToken(t) {
				return true
			}
		}
		return false
	}
	for key := range s.mustCells {
		if holds(key) {
			s.domainMustCopy()
			delete(s.mustCells, key)
		}
	}
	for key := range s.mustProv {
		if holds(key) {
			s.domainMustCopy()
			delete(s.mustProv, key)
		}
	}
	for _, f := range val.fields {
		s.domainDropMustByValue(*f)
	}
}

// domainClearMust drops every must-write fact. Havoc and a
// summary application call it before installing the facts they
// themselves establish: what they may write is not bounded by
// the cells they name.
//
//declscope:shared // the abstract domain, read by every other stage
func (s *domainState) domainClearMust() {
	s.mustCells = nil
	s.mustProv = nil
	s.mustAlias = nil
	s.mustID = domainWeakNextID.Add(1)
	s.mustShared = false
}

// domainMustCopy copies the must-write layer of s for writing,
// when it is shared with a clone.
func (s *domainState) domainMustCopy() {
	if !s.mustShared {
		return
	}
	mustCells := make(map[string]domainMustCell, len(s.mustCells))
	for key, fact := range s.mustCells {
		mustCells[key] = fact
	}
	mustProv := make(map[string]domainProv, len(s.mustProv))
	for key, prov := range s.mustProv {
		mustProv[key] = prov
	}
	mustAlias := make(map[string]string, len(s.mustAlias))
	for key, alias := range s.mustAlias {
		mustAlias[key] = alias
	}
	s.mustCells, s.mustProv, s.mustAlias = mustCells, mustProv, mustAlias
	s.mustShared = false
	s.mustID = domainWeakNextID.Add(1)
}

// domainWeakNextID is the next weak layer identity.
var domainWeakNextID atomic.Int64

// domainWeakCopy copies the weak layer of s for writing, when it
// is shared with a clone. The copy is shallow: the writers map
// of a key is copied by the write that changes that key, so a
// write copies the key maps and one writers map, not every
// weak write the state holds.
func (s *domainState) domainWeakCopy() {
	if !s.weakShared {
		return
	}
	weakCells := make(map[domainWeakKey]map[int]domainValue, len(s.weakCells))
	for key, writers := range s.weakCells {
		weakCells[key] = writers
	}
	weakProv := make(map[string]map[int]domainProv, len(s.weakProv))
	for typeKey, writers := range s.weakProv {
		weakProv[typeKey] = writers
	}
	s.weakCells, s.weakProv = weakCells, weakProv
	s.weakShared = false
	s.weakID = domainWeakNextID.Add(1)
}

// domainWeakCellWriters is the writers map of key, copied for
// writing: the layer it came from may be shared with a clone
// even when this state's layer is not.
func (s *domainState) domainWeakCellWriters(key domainWeakKey) map[int]domainValue {
	writers := s.weakCells[key]
	copied := make(map[int]domainValue, len(writers)+1)
	for writer, val := range writers {
		copied[writer] = val
	}
	s.weakCells[key] = copied
	return copied
}

// domainWeakProvWriters is domainWeakCellWriters for provenance.
func (s *domainState) domainWeakProvWriters(typeKey string) map[int]domainProv {
	writers := s.weakProv[typeKey]
	copied := make(map[int]domainProv, len(writers)+1)
	for writer, prov := range writers {
		copied[writer] = prov
	}
	s.weakProv[typeKey] = copied
	return copied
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
		s.domainWeakCellWriters(key)[writer] = joined
		return true
	}
	s.domainWeakCopy()
	if s.weakCells == nil {
		s.weakCells = make(map[domainWeakKey]map[int]domainValue)
	}
	s.domainWeakCellWriters(key)[writer] = val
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
	s.domainWeakProvWriters(typeKey)[writer] |= prov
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
		mustCells:  make(map[string]domainMustCell),
		mustProv:   make(map[string]domainProv),
		mustAlias:  make(map[string]string),
		weakID:     domainWeakNextID.Add(1),
		mustID:     domainWeakNextID.Add(1),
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
	out := &domainState{
		vals:       make(map[ssa.Value]domainValue, len(s.vals)),
		cells:      make(map[domainCell]domainValue, len(s.cells)),
		prov:       make(map[int]domainProv, len(s.prov)),
		concurrent: make(map[int]bool, len(s.concurrent)),
		deferred:   make(map[ssa.Instruction]*deferredSummaryAction, len(s.deferred)),
	}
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
	out.mustCells, out.mustProv, out.mustAlias = s.mustCells, s.mustProv, s.mustAlias
	out.mustID = s.mustID
	out.mustShared = true
	s.mustShared = true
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
	return s.joinIntoMust(e, o, pathJoin, true)
}

// joinIntoMust is joinInto, with mustIntersect saying whether
// must-write facts intersect. They do at a path join and an entry
// accumulation over calls. They do not when the global state joins
// an entry: that join is not another path or call, and clearing
// the facts there made a global field stored before an IIFE report
// inside it, however the entry had carried the fact in.
//
//declscope:shared // the abstract domain, read by every other stage
func (s *domainState) joinIntoMust(e *fixpointEngine, o *domainState, pathJoin, mustIntersect bool) bool {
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
	// Must-write facts intersect: a fact only one side holds is
	// not a fact of the join, and where both sides wrote, the
	// value or provenance is their join. This is the same for
	// a path join and an entry accumulation over calls.
	if mustIntersect && (s.mustID == 0 || s.mustID != o.mustID) {
		for key, fact := range s.mustCells {
			other, ok := o.mustCells[key]
			if !ok {
				s.domainMustCopy()
				delete(s.mustCells, key)
				changed = true
				continue
			}
			joined := fact.val
			if joined.joinInto(other.val) {
				fact.val = joined
				s.domainMustCopy()
				s.mustCells[key] = fact
				changed = true
			}
		}
		for key, prov := range s.mustProv {
			other, ok := o.mustProv[key]
			if !ok {
				s.domainMustCopy()
				delete(s.mustProv, key)
				changed = true
				continue
			}
			if prov|other != prov {
				s.domainMustCopy()
				s.mustProv[key] = prov | other
				changed = true
			}
		}
		for key, alias := range s.mustAlias {
			if o.mustAlias[key] != alias {
				s.domainMustCopy()
				delete(s.mustAlias, key)
				changed = true
			}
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
		len(s.weakCells) == len(o.weakCells) && len(s.weakProv) == len(o.weakProv) &&
		len(s.mustCells) == len(o.mustCells) && len(s.mustProv) == len(o.mustProv) &&
		len(s.mustAlias) == len(o.mustAlias)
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
	if v, ok := e.initialCells[cell]; ok {
		return v
	}
	v := e.domainInitialCellValueUncached(cell)
	if e.cellTypes[cell] == nil {
		// The cell's type is not recorded yet; what it holds
		// is asked again once a store or load names it.
		return v
	}
	if e.initialCells == nil {
		e.initialCells = make(map[domainCell]domainValue)
	}
	e.initialCells[cell] = v
	return v
}

func (e *fixpointEngine) domainInitialCellValueUncached(cell domainCell) domainValue {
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
