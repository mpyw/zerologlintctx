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
func domainSourceProv(s zerologapi.Sources, fresh uint8) domainProv {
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

// Freshness of a context value: fresh, other, or both.
//
//declscope:shared // transfer.go use it across the abstract interpretation
const (
	domainFreshOnly uint8 = 1 << iota
	domainOtherOnly
)

// Tokens of an abstract value that are not objects.
//
//declscope:shared // check.go, transfer.go use it across the abstract interpretation
const (
	domainTokenNil     = -1
	domainTokenUnknown = -2
)

// domainValue is an abstract value: a set of tokens, the freshness of a
// context value, the fields of a struct, array or tuple value, and a
// constant when every run gives the same one.
//
//declscope:shared // check.go, fixpoint.go, summary.go, transfer.go use it across the abstract interpretation
type domainValue struct {
	tokens   map[int]bool
	fresh    uint8
	fields   map[int]*domainValue
	constStr string
	constInt int64
	hasConst bool
	//
	//declscope:private
	bottom bool
}

// clone returns a deep copy of v.
//
//declscope:shared // fixpoint.go, summary.go, transfer.go use it across the abstract interpretation
func (v domainValue) clone() domainValue {
	out := domainValue{bottom: v.bottom, fresh: v.fresh, constStr: v.constStr, constInt: v.constInt, hasConst: v.hasConst}
	if v.tokens != nil {
		out.tokens = make(map[int]bool, len(v.tokens))
		for t := range v.tokens {
			out.tokens[t] = true
		}
	}
	if v.fields != nil {
		out.fields = make(map[int]*domainValue, len(v.fields))
		for i, f := range v.fields {
			c := f.clone()
			out.fields[i] = &c
		}
	}
	return out
}

// joinInto joins o into v, in place. v must be a clone the caller
// owns, or a value no other state shares.
//
//declscope:shared // fixpoint.go, summary.go, transfer.go use it across the abstract interpretation
func (v *domainValue) joinInto(o domainValue) {
	if o.bottom {
		return
	}
	if v.bottom {
		*v = o.clone()
		return
	}
	if len(o.tokens) > 0 {
		if v.tokens == nil {
			v.tokens = make(map[int]bool, len(o.tokens))
		}
		for t := range o.tokens {
			v.tokens[t] = true
		}
	}
	v.fresh |= o.fresh
	for i, f := range o.fields {
		if v.fields == nil {
			v.fields = make(map[int]*domainValue)
		}
		if cur, ok := v.fields[i]; ok {
			cur.joinInto(*f)
		} else {
			c := f.clone()
			v.fields[i] = &c
		}
	}
	if v.hasConst && (!o.hasConst || o.constStr != v.constStr) {
		v.hasConst, v.constStr, v.constInt = false, "", 0
	}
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
	if v.bottom != o.bottom || v.fresh != o.fresh || v.hasConst != o.hasConst || v.constStr != o.constStr ||
		len(v.tokens) != len(o.tokens) || len(v.fields) != len(o.fields) {
		return false
	}
	for t := range v.tokens {
		if !o.tokens[t] {
			return false
		}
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
//declscope:shared // transfer.go use it across the abstract interpretation
func domainTokenValue(t int) domainValue {
	return domainValue{tokens: map[int]bool{t: true}}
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
// site makes, one unknown object of a type, a global, or the address
// of a cell.
//
//declscope:shared // check.go, fixpoint.go, transfer.go use it across the abstract interpretation
type domainObject struct {
	kind        domainObjectKind
	typ         types.Type
	fn          *ssa.Function // for domainObjectFunc
	loop        bool          // its site is in a loop, or it summarizes many cells
	unknown     bool          // one unknown object of its type
	global      bool
	addrBase    int    // for domainObjectAddr: the domainObject whose cell it addresses
	addrPath    string // for domainObjectAddr: the cell path in addrBase
	defaultProv domainProv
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
	}
}

// clone returns a deep copy of s.
//
//declscope:shared // fixpoint.go, summary.go, transfer.go use it across the abstract interpretation
func (s *domainState) clone() *domainState {
	if s.bottom {
		return domainBottomState()
	}
	out := domainNewState()
	for v, val := range s.vals {
		out.vals[v] = val.clone()
	}
	for c, val := range s.cells {
		out.cells[c] = val.clone()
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
	return out
}

// joinInto joins o into s, in place, and reports whether s changed.
//
//declscope:shared // fixpoint.go, summary.go, transfer.go use it across the abstract interpretation
func (s *domainState) joinInto(o *domainState) bool {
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
			joined := cur.clone()
			joined.joinInto(val)
			if !joined.equal(cur) {
				s.vals[v] = joined
				changed = true
			}
		} else {
			s.vals[v] = val.clone()
			changed = true
		}
	}
	for c, val := range o.cells {
		if cur, ok := s.cells[c]; ok {
			joined := cur.clone()
			joined.joinInto(val)
			if !joined.equal(cur) {
				s.cells[c] = joined
				changed = true
			}
		} else {
			s.cells[c] = val.clone()
			changed = true
		}
	}
	for obj, p := range o.prov {
		if s.prov[obj]|p != s.prov[obj] {
			s.prov[obj] |= p
			changed = true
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
	return changed
}

// equal reports whether s and o are the same state.
//
//declscope:shared // summary.go, transfer.go use it across the abstract interpretation
func (s *domainState) equal(o *domainState) bool {
	if s.bottom || o.bottom {
		return s.bottom == o.bottom
	}
	probe := s.clone()
	return !probe.joinInto(o) && len(s.vals) == len(o.vals) &&
		len(s.cells) == len(o.cells) && len(s.prov) == len(o.prov)
}

// domainProvOf is the provenance of obj in s, or its default.
//
//declscope:shared // check.go, summary.go, transfer.go use it across the abstract interpretation
func (e *fixpointEngine) domainProvOf(s *domainState, obj int) domainProv {
	if p, ok := s.prov[obj]; ok && p != 0 {
		return p
	}
	return e.objects[obj].defaultProv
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

// domainUnknownValue is a value of type t the analysis cannot see.
//
//declscope:shared // summary.go, transfer.go use it across the abstract interpretation
func (e *fixpointEngine) domainUnknownValue(t types.Type) domainValue {
	if t == nil {
		return domainValue{tokens: map[int]bool{domainTokenUnknown: true}}
	}
	if domainIsComposite(t) {
		v := domainValue{fields: make(map[int]*domainValue)}
		for i, ft := range domainFieldTypes(t) {
			f := e.domainUnknownValue(ft)
			v.fields[i] = &f
		}
		return v
	}
	switch t.Underlying().(type) {
	case *types.Pointer, *types.Interface, *types.Slice, *types.Map, *types.Chan:
		// One unknown object of the type: two parameters of the
		// same pointer type may be equal, and a field written
		// through one is read through the other (#453).
		v := domainTokenValue(e.unknownObj(t))
		if zerologapi.IsContextType(t) {
			v.fresh = domainOtherOnly
		}
		return v
	case *types.Signature:
		return domainValue{tokens: map[int]bool{domainTokenUnknown: true}}
	}
	if zerologapi.TypeOf(t) != zerologapi.TypeNone {
		return domainTokenValue(e.unknownObj(t))
	}
	return domainValue{}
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
		return domainTokenValue(site)
	}
	if domainIsComposite(t) {
		v := domainValue{fields: make(map[int]*domainValue)}
		for i, ft := range domainFieldTypes(t) {
			fsite := -1
			if site >= 0 {
				fsite = e.addrObj(site, strconv.Itoa(i), ft)
			}
			f := e.domainZeroValue(ft, fsite)
			v.fields[i] = &f
		}
		return v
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
