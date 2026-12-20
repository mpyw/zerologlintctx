// Package abstract is the forward abstract interpretation of
// docs/REDESIGN.md (#454), behind the analyzer's -abstract flag. It
// imports zerologapi for what a zerolog call does, and nothing of
// internal/chain or internal/ssaflow: the state, the transfer of each
// instruction form, the fixpoint over blocks and summaries, and the
// verdict at a terminator are the domain of the redesign, as pinned
// by its prototype decisions.
package abstract

import (
	"fmt"
	"go/types"
	"strconv"
	"strings"
	"sync/atomic"

	"golang.org/x/tools/go/ssa"

	"github.com/mpyw/zerologlintctx/internal/zerologapi"
)

// domainProv is a set of provenances of an abstract event or Logger domainObject:
// where its context may have come from. An domainObject must have context
// when its set is a non-empty subset of {event, context, stored}.
//
//declscope:shared // transfer.go use it across the abstract interpretation
type domainProv uint16

// The provenances.
//
//declscope:shared // check.go, fixpoint.go, transfer.go use it across the abstract interpretation
const (
	domainProvNone domainProv = 1 << iota
	//declscope:private
	domainProvEvent
	//declscope:private
	domainProvContext
	//declscope:private
	domainProvStored
	domainProvFresh
	domainProvDisabled
	domainProvUnknown
)

// domainProvGood is every provenance that carries the context.
const domainProvGood = domainProvEvent | domainProvContext | domainProvStored

// mustHaveContext reports whether every provenance in p carries the
// context. The empty set is bottom and does not count.
//
//declscope:shared // check.go use it across the abstract interpretation
func (p domainProv) mustHaveContext() bool {
	return p != 0 && p&^domainProvGood == 0
}

// domainSourceProv is the provenance a KindSource call with source s sets,
// given the freshness of its argument: fresh only when the argument
// must be fresh.
//
//declscope:shared // transfer.go use it across the abstract interpretation
func domainSourceProv(s zerologapi.Sources, fresh domainFreshness) domainProv {
	if fresh == domainFreshOnly {
		return domainProvFresh
	}
	switch s {
	case zerologapi.SourceEvent:
		return domainProvEvent
	case zerologapi.SourceContext:
		return domainProvContext
	case zerologapi.SourceStored:
		return domainProvStored
	}
	return domainProvUnknown
}

// domainKeepsProv filters p to the sources keeps names, turning the rest
// into none, as a chain or handoff call does.
//
//declscope:shared // transfer.go use it across the abstract interpretation
func domainKeepsProv(p domainProv, keeps zerologapi.Sources) domainProv {
	var out domainProv
	if keeps&zerologapi.SourceEvent != 0 && p&domainProvEvent != 0 {
		out |= domainProvEvent
	}
	if keeps&zerologapi.SourceContext != 0 && p&domainProvContext != 0 {
		out |= domainProvContext
	}
	if keeps&zerologapi.SourceStored != 0 && p&domainProvStored != 0 {
		out |= domainProvStored
	}
	if p&domainProvDisabled != 0 {
		out |= domainProvDisabled
	}
	if p&^(out|domainProvDisabled) != 0 {
		// A provenance the call does not keep becomes none: the
		// value made from it logs without the context the dropped
		// provenance carried.
		out |= domainProvNone
	}
	if p == 0 {
		out = domainProvNone
	}
	return out
}

// domainFreshness is the freshness of a context value: fresh,
// other, or both, joined by union.
//
//declscope:shared // transfer.go uses it across the abstract interpretation
type domainFreshness uint8

//declscope:shared // transfer.go uses it across the abstract interpretation
const (
	domainFreshOnly domainFreshness = 1 << iota
	domainOtherOnly
)

// domainToken is one token of a points-to set: an abstract object
// by its index, or one of the two tokens that are not objects.
//
//declscope:shared // check.go, transfer.go use it across the abstract interpretation
type domainToken int

//declscope:shared // check.go, transfer.go use it across the abstract interpretation
const (
	domainTokenNil     domainToken = -1
	domainTokenUnknown domainToken = -2
)

// object is the abstract object t names, and whether it names one.
//
//declscope:shared // check.go, transfer.go use it across the abstract interpretation
func (t domainToken) object() (int, bool) {
	return int(t), t >= 0
}

// domainPointsTo is the points-to part of an abstract value: a
// sorted set of tokens, shared between copies, so a join that
// grows it makes a new slice. A set naming more objects than the
// cap collapses to the unknown token, keeping nil, and the
// collapse is sticky under join, so which objects arrived first
// does not reach the verdict.
//
//declscope:shared // check.go, transfer.go use it across the abstract interpretation
type domainPointsTo struct {
	//declscope:shared // check.go, transfer.go read it across the abstract interpretation
	tokens []domainToken
	//
	//declscope:private
	collapsed bool
}

// has reports whether p may hold token t.
func (p domainPointsTo) has(t domainToken) bool {
	for _, token := range p.tokens {
		if token == t {
			return true
		}
		if token > t {
			return false
		}
	}
	return false
}

// add adds token t to p, in place on a copy the caller owns.
func (p *domainPointsTo) add(t domainToken) {
	if p.collapsed {
		if t == domainTokenNil && !p.has(t) {
			p.tokens = []domainToken{domainTokenNil, domainTokenUnknown}
		}
		return
	}
	if p.has(t) {
		return
	}
	if t >= 0 && len(p.tokens) >= 64 {
		tokens := []domainToken{domainTokenUnknown}
		if p.has(domainTokenNil) {
			tokens = []domainToken{domainTokenNil, domainTokenUnknown}
		}
		p.tokens = tokens
		p.collapsed = true
		return
	}
	tokens := make([]domainToken, 0, len(p.tokens)+1)
	inserted := false
	for _, token := range p.tokens {
		if !inserted && t < token {
			tokens = append(tokens, t)
			inserted = true
		}
		tokens = append(tokens, token)
	}
	if !inserted {
		tokens = append(tokens, t)
	}
	p.tokens = tokens
}

// without is p with token t removed.
func (p domainPointsTo) without(t domainToken) domainPointsTo {
	if !p.has(t) {
		return p
	}
	tokens := make([]domainToken, 0, len(p.tokens)-1)
	for _, token := range p.tokens {
		if token != t {
			tokens = append(tokens, token)
		}
	}
	p.tokens = tokens
	return p
}

// joinInto joins o into p and reports whether p changed.
func (p *domainPointsTo) joinInto(o domainPointsTo) bool {
	changed := false
	if o.collapsed && !p.collapsed {
		p.collapsed = true
		tokens := []domainToken{domainTokenUnknown}
		if p.has(domainTokenNil) || o.has(domainTokenNil) {
			tokens = []domainToken{domainTokenNil, domainTokenUnknown}
		}
		p.tokens = tokens
		changed = true
	}
	for _, t := range o.tokens {
		if !p.has(t) {
			p.add(t)
			changed = true
		}
	}
	return changed
}

// equal reports whether p and o are the same points-to set.
func (p domainPointsTo) equal(o domainPointsTo) bool {
	if p.collapsed != o.collapsed || len(p.tokens) != len(o.tokens) {
		return false
	}
	for i, t := range p.tokens {
		if o.tokens[i] != t {
			return false
		}
	}
	return true
}

// domainConst is the flat constant lattice of an abstract value:
// one constant when every run gives the same one, and nothing
// when they may differ. It is outside the domain the verdict
// reads; it folds branches and indexes.
//
//declscope:shared // transfer.go uses it across the abstract interpretation
type domainConst struct {
	//declscope:shared // transfer.go reads and writes it across the abstract interpretation
	str string
	//declscope:shared // transfer.go reads and writes it across the abstract interpretation
	num int64
	//declscope:shared // transfer.go reads and writes it across the abstract interpretation
	has bool
}

// joinInto joins o into c and reports whether c changed: two
// different constants, or a constant and no constant, join to no
// constant.
func (c *domainConst) joinInto(o domainConst) bool {
	if c.has && (!o.has || o.str != c.str) {
		*c = domainConst{}
		return true
	}
	return false
}

// domainValue is an abstract value: its points-to set, the
// freshness of a context value, the fields of a struct, array or
// tuple value, and a constant. The field map is shared between
// copies; a join that grows a field copies it, so a value can be
// copied by copying the struct.
//
//declscope:shared // check.go, fixpoint.go, summary.go, transfer.go use it across the abstract interpretation
type domainValue struct {
	//declscope:shared // check.go, transfer.go read it across the abstract interpretation
	points domainPointsTo
	//declscope:shared // transfer.go reads and writes it across the abstract interpretation
	fresh domainFreshness
	//declscope:shared // summary.go, transfer.go read it across the abstract interpretation
	fields map[int]*domainValue
	//declscope:shared // transfer.go reads and writes it across the abstract interpretation
	constant domainConst
	//
	//declscope:private
	bottom bool
}

// clone returns a copy of v. The token slice and the field map are
// shared; joinInto copies either before it grows it.
//
//declscope:shared // fixpoint.go, summary.go, transfer.go use it across the abstract interpretation
func (v domainValue) clone() domainValue {
	return v
}

// hasToken reports whether v may hold token t.
//
//declscope:shared // transfer.go uses it across the abstract interpretation
func (v domainValue) hasToken(t domainToken) bool {
	return v.points.has(t)
}

// addToken adds token t to v, in place on a copy the caller owns.
//
//declscope:shared // transfer.go uses it across the abstract interpretation
func (v *domainValue) addToken(t domainToken) {
	v.points.add(t)
}

// withoutToken is v with token t removed.
//
//declscope:shared // transfer.go uses it across the abstract interpretation
func (v domainValue) withoutToken(t domainToken) domainValue {
	v.points = v.points.without(t)
	return v
}

// joinInto joins o into v, in place on a copy the caller owns, and
// reports whether v changed: the join of each part of the value.
//
//declscope:shared // fixpoint.go, summary.go, transfer.go use it across the abstract interpretation
func (v *domainValue) joinInto(o domainValue) bool {
	if o.bottom {
		return false
	}
	if v.bottom {
		*v = o
		return true
	}
	changed := v.points.joinInto(o.points)
	if v.fresh|o.fresh != v.fresh {
		v.fresh |= o.fresh
		changed = true
	}
	for i, f := range o.fields {
		cur, ok := v.fields[i]
		if !ok {
			fields := make(map[int]*domainValue, len(v.fields)+1)
			for j, g := range v.fields {
				fields[j] = g
			}
			c := *f
			fields[i] = &c
			v.fields = fields
			changed = true
			continue
		}
		joined := *cur
		if joined.joinInto(*f) {
			fields := make(map[int]*domainValue, len(v.fields))
			for j, g := range v.fields {
				fields[j] = g
			}
			fields[i] = &joined
			v.fields = fields
			changed = true
		}
	}
	if v.constant.joinInto(o.constant) {
		changed = true
	}
	return changed
}

// domainBottomValue is the value no run gives: the identity of join.
//
//declscope:shared // summary.go, transfer.go use it across the abstract interpretation
func domainBottomValue() domainValue {
	return domainValue{bottom: true}
}

// equal reports whether v and o are the same abstract value.
//
//declscope:shared // summary.go, transfer.go use it across the abstract interpretation
func (v domainValue) equal(o domainValue) bool {
	if v.bottom != o.bottom || !v.points.equal(o.points) || v.fresh != o.fresh ||
		v.constant != o.constant || len(v.fields) != len(o.fields) {
		return false
	}
	for i, f := range v.fields {
		g, ok := o.fields[i]
		if !ok || !f.equal(*g) {
			return false
		}
	}
	return true
}

// domainTokenValue is the value holding only token t.
//
//declscope:shared // transfer.go uses it across the abstract interpretation
func domainTokenValue(t domainToken) domainValue {
	return domainValue{points: domainPointsTo{tokens: []domainToken{t}}}
}

// domainObjectValue is the value holding only object obj.
//
//declscope:shared // fixpoint.go, transfer.go use it across the abstract interpretation
func domainObjectValue(obj int) domainValue {
	return domainTokenValue(domainToken(obj))
}

// domainObjectKind is what an abstract object stands for.
//
//declscope:shared // fixpoint.go use it across the abstract interpretation
type domainObjectKind int

//declscope:shared // fixpoint.go, transfer.go use it across the abstract interpretation
const (
	domainObjectCell domainObjectKind = iota // an allocation, a slice, map or channel, a composite
	domainObjectEvent
	domainObjectLogger
	domainObjectContext
	domainObjectFunc
	domainObjectAddr // the address of a field or element cell of another domainObject
	domainObjectUnknown
)

// domainObject is an abstract object: the concrete objects one allocation
// site makes, the unknown object of one origin, a global, or the
// address of a cell. Two different objects of one type may alias
// when at least one of them is unknown, a global counting as
// unknown; two sites never do. A write to one weak-writes the
// cells and provenance of the others it may alias, kept by writer
// in the state (domainWeakKey), and a load or a provenance read
// joins them.
//
//declscope:shared // check.go, fixpoint.go, summary.go, transfer.go use it across the abstract interpretation
type domainObject struct {
	kind domainObjectKind
	typ  types.Type
	// typeKey names typ with package paths, for may-alias and the
	// weak writes kept by type.
	typeKey string
	fn      *ssa.Function // for domainObjectFunc
	// siteFn is the function its site or origin is in, or nil for a
	// global and the generic unknown object of a type. A site of
	// another function summarizes the instances other calls made.
	siteFn  *ssa.Function
	loop    bool // its site is in a loop, or it summarizes many cells
	unknown bool // the unknown object of one origin
	global  bool
	// single reports whether an unknown object is one concrete
	// instance for the whole run, as a parameter is: a store
	// through it overwrites that instance's cell, and the weak
	// writes cover its aliases. An origin that summarizes many
	// instances is not single, and a strong update on it needs
	// the site conditions.
	single bool
	// depth is how many materialized cells an unknown origin is
	// from the parameter, global or call it started at. Past a
	// small depth a materialized origin is the generic unknown
	// object, so p = p.next in a loop does not make a new origin
	// per iteration.
	depth       int
	generic     bool   // the generic unknown object of its type
	addrBase    int    // for domainObjectAddr: the domainObject whose cell it addresses
	addrPath    string // for domainObjectAddr: the cell path in addrBase
	defaultProv domainProv
}

// domainMayAliasClass reports whether o is of unknown class for
// may-alias: an unknown object, or a global a parameter may point
// at.
//
//declscope:shared // summary.go, transfer.go use it across the abstract interpretation
func (o domainObject) domainMayAliasClass() bool {
	return o.unknown || o.global
}

// domainCell is a place that holds an abstract value: a field or element
// of an abstract object, at a path of field and index selections.
// The empty path is what a pointer points to; a path with a "*"
// element is a summary cell (a computed index, a map value, a
// channel element).
//
//declscope:shared // fixpoint.go, summary.go, transfer.go use it across the abstract interpretation
type domainCell struct {
	obj  int
	path string
}

// isSummary reports whether c is a summary cell, standing for many
// concrete cells.
//
//declscope:shared // transfer.go use it across the abstract interpretation
func (c domainCell) isSummary() bool {
	return strings.Contains(c.path, "*")
}

// domainFieldPath extends path by one selection.
//
//declscope:shared // transfer.go use it across the abstract interpretation
func domainFieldPath(path string, sel string) string {
	if path == "" {
		return sel
	}
	return path + "." + sel
}

// domainWeakKey names the cells a weak write reaches: the same path
// in every object of one type. The writes are kept by writer
// object, so a load joins every writer but its own object, and a
// known-site writer only when the cell read is an unknown object's:
// that is the may-alias fan-out with the unmaterialized alias cells
// left unmaterialized, and nothing dropped.
//
//declscope:shared // summary.go, transfer.go use it across the abstract interpretation
type domainWeakKey struct {
	typeKey string
	path    string
}

// domainState is the abstract state at a program point.
//
//declscope:shared // check.go, fixpoint.go, summary.go, transfer.go use it across the abstract interpretation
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
//declscope:shared // summary.go, transfer.go use it across the abstract interpretation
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
//declscope:shared // summary.go, transfer.go use it across the abstract interpretation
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
//declscope:shared // fixpoint.go, summary.go use it across the abstract interpretation
func domainBottomState() *domainState {
	return &domainState{bottom: true}
}

// domainNewState is an empty reachable state.
//
//declscope:shared // fixpoint.go, summary.go use it across the abstract interpretation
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
//declscope:shared // fixpoint.go, summary.go, transfer.go use it across the abstract interpretation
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
//declscope:shared // fixpoint.go, summary.go, transfer.go use it across the abstract interpretation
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
//declscope:shared // summary.go, transfer.go use it across the abstract interpretation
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
//declscope:shared // check.go, summary.go, transfer.go use it across the abstract interpretation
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
//declscope:shared // transfer.go use it across the abstract interpretation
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

// domainRelevantType reports whether a value of type t may carry
// what the verdict reads: a zerolog value, a context, a func value
// whose summary writes, an interface that may hold any of those,
// or a composite or container that may hold a relevant value.
// The state holds no token, cell, weak write or provenance for an
// irrelevant type (the relevance slicing of docs/REDESIGN.md,
// step 5); a basic value is kept only as a constant.
//
//declscope:shared // fixpoint.go, summary.go, transfer.go use it across the abstract interpretation
func (e *fixpointEngine) domainRelevantType(t types.Type) bool {
	if t == nil {
		return false
	}
	if v, ok := e.relevantTypes[t]; ok {
		return v
	}
	v, tainted := e.domainRelevantTypeIn(t, make(map[types.Type]bool))
	if !tainted {
		if e.relevantTypes == nil {
			e.relevantTypes = make(map[types.Type]bool)
		}
		e.relevantTypes[t] = v
	}
	return v
}

// domainRelevantTypeIn is domainRelevantType under the types
// already being decided in active: a cycle through a recursive
// type contributes nothing by itself, and a result that depended
// on that is tainted and not cached, since the ancestor may yet
// turn out relevant through another field.
func (e *fixpointEngine) domainRelevantTypeIn(t types.Type, active map[types.Type]bool) (bool, bool) {
	if zerologapi.TypeOf(t) != zerologapi.TypeNone || zerologapi.IsContextType(t) {
		return true, false
	}
	if v, ok := e.relevantTypes[t]; ok {
		return v, false
	}
	if active[t] {
		return false, true
	}
	active[t] = true
	defer delete(active, t)
	anyOf := func(ts []types.Type) (bool, bool) {
		tainted := false
		for _, ft := range ts {
			v, tt := e.domainRelevantTypeIn(ft, active)
			tainted = tainted || tt
			if v {
				return true, tainted
			}
		}
		return false, tainted
	}
	switch u := t.Underlying().(type) {
	case *types.Basic:
		return u.Kind() == types.UnsafePointer, false
	case *types.Pointer:
		return e.domainRelevantTypeIn(u.Elem(), active)
	case *types.Slice:
		return e.domainRelevantTypeIn(u.Elem(), active)
	case *types.Map:
		return e.domainRelevantTypeIn(u.Elem(), active)
	case *types.Chan:
		return e.domainRelevantTypeIn(u.Elem(), active)
	case *types.Array:
		return e.domainRelevantTypeIn(u.Elem(), active)
	case *types.Interface, *types.Signature:
		// An interface may hold a zerolog value or a func
		// literal; a func value's summary may write what it
		// captured, whatever its signature says.
		return true, false
	case *types.Struct:
		fields := make([]types.Type, u.NumFields())
		for i := range fields {
			fields[i] = u.Field(i).Type()
		}
		return anyOf(fields)
	case *types.Tuple:
		fields := make([]types.Type, u.Len())
		for i := range fields {
			fields[i] = u.At(i).Type()
		}
		return anyOf(fields)
	}
	return false, false
}

// domainBasicType reports whether t is a basic type whose value
// the state keeps as a constant, for branch and index folding.
//
//declscope:shared // transfer.go uses it across the abstract interpretation
func domainBasicType(t types.Type) bool {
	if t == nil {
		return false
	}
	basic, ok := t.Underlying().(*types.Basic)
	return ok && basic.Kind() != types.UnsafePointer
}

// domainKeepType reports whether the state holds a value of type
// t at all: a relevant type, or a basic type as a constant.
//
//declscope:shared // summary.go, transfer.go use it across the abstract interpretation
func (e *fixpointEngine) domainKeepType(t types.Type) bool {
	return domainBasicType(t) || e.domainRelevantType(t)
}

// domainTypeString names a type with package paths, for unknown objects.
//
//declscope:shared // fixpoint.go use it across the abstract interpretation
func domainTypeString(t types.Type) string {
	return types.TypeString(t, func(p *types.Package) string { return p.Path() })
}

// domainIsComposite reports whether a value of type t is held by its
// fields: a struct or array that is not a zerolog type, or a tuple.
//
//declscope:shared // transfer.go use it across the abstract interpretation
func domainIsComposite(t types.Type) bool {
	if zerologapi.TypeOf(t) != zerologapi.TypeNone {
		return false
	}
	switch u := t.Underlying().(type) {
	case *types.Struct, *types.Tuple:
		return true
	case *types.Array:
		// A huge array is one cell, not a field per element:
		// [1<<20]byte in a corpus module must not make a
		// million cells.
		return u.Len() <= 1024
	}
	return false
}

// domainFieldTypes returns the types of the fields of a composite type.
//
//declscope:shared // transfer.go use it across the abstract interpretation
func domainFieldTypes(t types.Type) []types.Type {
	switch u := t.Underlying().(type) {
	case *types.Struct:
		out := make([]types.Type, u.NumFields())
		for i := range out {
			out[i] = u.Field(i).Type()
		}
		return out
	case *types.Array:
		out := make([]types.Type, u.Len())
		for i := range out {
			out[i] = u.Elem()
		}
		return out
	case *types.Tuple:
		out := make([]types.Type, u.Len())
		for i := range out {
			out[i] = u.At(i).Type()
		}
		return out
	}
	return nil
}

// domainUnknownValue is a value of type t the analysis cannot see,
// with no origin it can name: the generic unknown object of its
// type, summarizing many instances.
//
//declscope:shared // summary.go, transfer.go use it across the abstract interpretation
func (e *fixpointEngine) domainUnknownValue(t types.Type) domainValue {
	if t == nil {
		return domainTokenValue(domainTokenUnknown)
	}
	key := domainTypeString(t)
	if v, ok := e.unknownValues[key]; ok {
		return v
	}
	v := e.domainUnknownOriginValue(t, "", false, nil)
	e.unknownValues[key] = v
	return v
}

// domainUnknownOriginValue is a value of type t from the unknown
// origin origin names, in the function fn: one unknown object of
// that origin and type. single says the origin is one concrete
// instance for the whole run, as a parameter is. An empty origin
// is the generic unknown object of the type. The fields of a
// composite value are origins under it, field by field.
//
//declscope:shared // summary.go, transfer.go use it across the abstract interpretation
func (e *fixpointEngine) domainUnknownOriginValue(t types.Type, origin string, single bool, fn *ssa.Function) domainValue {
	return e.domainUnknownOriginDepth(t, origin, single, fn, 0)
}

// domainUnknownOriginDepth is domainUnknownOriginValue for an
// origin depth materialized cells from its root.
func (e *fixpointEngine) domainUnknownOriginDepth(t types.Type, origin string, single bool, fn *ssa.Function, depth int) domainValue {
	if t == nil {
		return domainTokenValue(domainTokenUnknown)
	}
	if domainIsComposite(t) {
		v := domainValue{fields: make(map[int]*domainValue)}
		for i, ft := range domainFieldTypes(t) {
			if !e.domainKeepType(ft) {
				continue
			}
			fieldOrigin := ""
			if origin != "" {
				fieldOrigin = origin + "/" + strconv.Itoa(i)
			}
			f := e.domainUnknownOriginDepth(ft, fieldOrigin, single, fn, depth)
			v.fields[i] = &f
		}
		return v
	}
	if !e.domainRelevantType(t) {
		return domainValue{}
	}
	switch t.Underlying().(type) {
	case *types.Pointer, *types.Interface, *types.Slice, *types.Map, *types.Chan:
		v := domainObjectValue(e.originObj(origin, t, single, fn, depth))
		if zerologapi.IsContextType(t) {
			v.fresh = domainOtherOnly
		}
		return v
	case *types.Signature:
		return domainTokenValue(domainTokenUnknown)
	}
	if zerologapi.TypeOf(t) != zerologapi.TypeNone {
		return domainObjectValue(e.originObj(origin, t, single, fn, depth))
	}
	return domainValue{}
}

// domainMaterializedValue is the unknown value a load of cell
// first materializes, for an unknown or global object: the origin
// of that cell, one deeper than its object. Past the depth bound,
// and for the generic unknown object, it is the generic unknown
// object of the type, so a recursive type does not make a new
// origin per load in a loop.
//
//declscope:shared // transfer.go uses it across the abstract interpretation
func (e *fixpointEngine) domainMaterializedValue(t types.Type, cell domainCell) domainValue {
	obj := e.objects[cell.obj]
	if obj.depth >= 2 || obj.generic {
		return e.domainUnknownValue(t)
	}
	return e.domainUnknownOriginDepth(t,
		fmt.Sprintf("cell:%d:%s", cell.obj, cell.path), false, nil, obj.depth+1)
}

// domainZeroValue is the zero value of type t. A zerolog value in it holds
// the domainObject site (the cell it sits in, or its address), whose
// provenance is none; site is -1 when there is none, and the value
// is then unknown.
//
//declscope:shared // transfer.go use it across the abstract interpretation
func (e *fixpointEngine) domainZeroValue(t types.Type, site int) domainValue {
	if t == nil {
		return domainValue{}
	}
	if zerologapi.TypeOf(t) != zerologapi.TypeNone {
		// A *Logger or *Event zero is nil; a Logger or Context zero
		// is a value with no context.
		if _, isPtr := types.Unalias(t).Underlying().(*types.Pointer); isPtr {
			return domainTokenValue(domainTokenNil)
		}
		if site < 0 {
			return e.domainUnknownValue(t)
		}
		return domainObjectValue(site)
	}
	if domainIsComposite(t) {
		v := domainValue{fields: make(map[int]*domainValue)}
		for i, ft := range domainFieldTypes(t) {
			if !e.domainKeepType(ft) {
				continue
			}
			fsite := -1
			if site >= 0 {
				fsite = e.addrObj(site, strconv.Itoa(i), ft)
			}
			f := e.domainZeroValue(ft, fsite)
			v.fields[i] = &f
		}
		return v
	}
	if !e.domainRelevantType(t) {
		return domainValue{}
	}
	switch t.Underlying().(type) {
	case *types.Pointer, *types.Interface, *types.Signature,
		*types.Slice, *types.Map, *types.Chan:
		v := domainTokenValue(domainTokenNil)
		if zerologapi.IsContextType(t) {
			v.fresh = domainOtherOnly
		}
		return v
	}
	return domainValue{}
}

// domainSiteKey names an instruction as an allocation site.
//
//declscope:shared // fixpoint.go use it across the abstract interpretation
func domainSiteKey(instr ssa.Instruction) string {
	return fmt.Sprintf("site:%p", instr)
}
