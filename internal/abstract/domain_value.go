// Package abstract is the forward abstract interpretation of
// docs/REDESIGN.md (#454), behind the analyzer's -abstract flag. It
// imports zerologapi for what a zerolog call does, and nothing of
// internal/chain or internal/ssaflow: the state, the transfer of each
// instruction form, the fixpoint over blocks and summaries, and the
// verdict at a terminator are the domain of the redesign, as pinned
// by its prototype decisions.
//
//declscope:namespace domain
package abstract

import (
	"github.com/mpyw/zerologlintctx/internal/zerologapi"
)

// domainProv is a set of provenances of an abstract event or Logger domainObject:
// where its context may have come from. An domainObject must have context
// when its set is a non-empty subset of {event, context, stored}.
//
//declscope:shared // the abstract domain, read by every other stage
type domainProv uint16

// The provenances.
//
//declscope:shared // the abstract domain, read by every other stage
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
//declscope:shared // the abstract domain, read by every other stage
func (p domainProv) mustHaveContext() bool {
	return p != 0 && p&^domainProvGood == 0
}

// domainSourceProv is the provenance a KindSource call with source s sets,
// given the freshness of its argument: fresh only when the argument
// must be fresh.
//
//declscope:shared // the abstract domain, read by every other stage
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
//declscope:shared // the abstract domain, read by every other stage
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
//declscope:shared // the abstract domain, read by every other stage
type domainFreshness uint8

//declscope:shared // the abstract domain, read by every other stage
const (
	domainFreshOnly domainFreshness = 1 << iota
	domainOtherOnly
)

// domainToken is one token of a points-to set: an abstract object
// by its index, or one of the two tokens that are not objects.
//
//declscope:shared // the abstract domain, read by every other stage
type domainToken int

//declscope:shared // the abstract domain, read by every other stage
const (
	domainTokenNil     domainToken = -1
	domainTokenUnknown domainToken = -2
)

// object is the abstract object t names, and whether it names one.
//
//declscope:shared // the abstract domain, read by every other stage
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
//declscope:shared // the abstract domain, read by every other stage
type domainPointsTo struct {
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

// joinInto joins o into p and reports whether p changed. Both
// sets are sorted, so one merge pass decides it, with no
// allocation when o is already held.
func (p *domainPointsTo) joinInto(o domainPointsTo) bool {
	if o.collapsed && !p.collapsed {
		p.collapsed = true
		p.tokens = []domainToken{domainTokenUnknown}
		if o.has(domainTokenNil) {
			p.tokens = []domainToken{domainTokenNil, domainTokenUnknown}
		}
		return true
	}
	if p.collapsed {
		if o.has(domainTokenNil) && !p.has(domainTokenNil) {
			p.tokens = []domainToken{domainTokenNil, domainTokenUnknown}
			return true
		}
		return false
	}
	// Is o already held?
	i := 0
	held := true
	for _, t := range o.tokens {
		for i < len(p.tokens) && p.tokens[i] < t {
			i++
		}
		if i >= len(p.tokens) || p.tokens[i] != t {
			held = false
			break
		}
	}
	if held {
		return false
	}
	merged := make([]domainToken, 0, len(p.tokens)+len(o.tokens))
	a, b := 0, 0
	for a < len(p.tokens) && b < len(o.tokens) {
		switch {
		case p.tokens[a] < o.tokens[b]:
			merged = append(merged, p.tokens[a])
			a++
		case p.tokens[a] > o.tokens[b]:
			merged = append(merged, o.tokens[b])
			b++
		default:
			merged = append(merged, p.tokens[a])
			a++
			b++
		}
	}
	merged = append(merged, p.tokens[a:]...)
	merged = append(merged, o.tokens[b:]...)
	if len(merged) > 64 && merged[len(merged)-65] >= 0 {
		p.tokens = []domainToken{domainTokenUnknown}
		if merged[0] == domainTokenNil {
			p.tokens = []domainToken{domainTokenNil, domainTokenUnknown}
		}
		p.collapsed = true
		return true
	}
	p.tokens = merged
	return true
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
//declscope:shared // the abstract domain, read by every other stage
type domainConst struct {
	str string
	num int64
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
//declscope:shared // the abstract domain, read by every other stage
type domainValue struct {
	points   domainPointsTo
	fresh    domainFreshness
	fields   map[int]*domainValue
	constant domainConst
	//
	//declscope:private
	bottom bool
}

// clone returns a copy of v. The token slice and the field map are
// shared; joinInto copies either before it grows it.
//
//declscope:shared // the abstract domain, read by every other stage
func (v domainValue) clone() domainValue {
	return v
}

// isBottom reports whether v is the value no run gives.
//
//declscope:shared // the abstract domain, read by every other stage
func (v domainValue) isBottom() bool {
	return v.bottom
}

// hasToken reports whether v may hold token t.
//
//declscope:shared // the abstract domain, read by every other stage
func (v domainValue) hasToken(t domainToken) bool {
	return v.points.has(t)
}

// addToken adds token t to v, in place on a copy the caller owns.
//
//declscope:shared // the abstract domain, read by every other stage
func (v *domainValue) addToken(t domainToken) {
	v.bottom = false
	v.points.add(t)
}

// withoutToken is v with token t removed.
//
//declscope:shared // the abstract domain, read by every other stage
func (v domainValue) withoutToken(t domainToken) domainValue {
	v.points = v.points.without(t)
	return v
}

// joinInto joins o into v, in place on a copy the caller owns, and
// reports whether v changed: the join of each part of the value.
//
//declscope:shared // the abstract domain, read by every other stage
func (v *domainValue) joinInto(o domainValue) bool {
	if o.bottom {
		return false
	}
	if v.bottom {
		*v = o
		return true
	}
	if v.sameIdentity(o) {
		return false
	}
	changed := v.points.joinInto(o.points)
	if v.fresh|o.fresh != v.fresh {
		v.fresh |= o.fresh
		changed = true
	}
	// The field map is shared with the copies of v, so a join
	// that grows a field copies it once, however many fields grow.
	var fields map[int]*domainValue
	for i, f := range o.fields {
		cur, ok := v.fields[i]
		joined := domainValue{}
		if ok {
			joined = *cur
			if !joined.joinInto(*f) {
				continue
			}
		} else {
			joined = *f
		}
		if fields == nil {
			fields = make(map[int]*domainValue, len(v.fields)+len(o.fields))
			for j, g := range v.fields {
				fields[j] = g
			}
		}
		c := joined
		fields[i] = &c
		changed = true
	}
	if fields != nil {
		v.fields = fields
	}
	if v.constant.joinInto(o.constant) {
		changed = true
	}
	return changed
}

// sameIdentity reports whether v and o are copies of one value:
// the same token slice, freshness, constant and field values, by
// identity rather than by walking them. A state clone shares all
// of these, so a join of a cloned state with the state it came
// from — the common join at a block edge — decides each value
// here instead of merging its token set and fields again.
func (v domainValue) sameIdentity(o domainValue) bool {
	if v.fresh != o.fresh || v.constant != o.constant ||
		v.points.collapsed != o.points.collapsed ||
		len(v.points.tokens) != len(o.points.tokens) ||
		len(v.fields) != len(o.fields) {
		return false
	}
	if len(v.points.tokens) > 0 &&
		&v.points.tokens[0] != &o.points.tokens[0] {
		return false
	}
	for i, f := range v.fields {
		if o.fields[i] != f {
			return false
		}
	}
	return true
}

// domainBottomValue is the value no run gives: the identity of join.
//
//declscope:shared // the abstract domain, read by every other stage
func domainBottomValue() domainValue {
	return domainValue{bottom: true}
}

// equal reports whether v and o are the same abstract value.
//
//declscope:shared // the abstract domain, read by every other stage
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
//declscope:shared // the abstract domain, read by every other stage
func domainTokenValue(t domainToken) domainValue {
	return domainValue{points: domainPointsTo{tokens: []domainToken{t}}}
}

// domainObjectValue is the value holding only object obj.
//
//declscope:shared // the abstract domain, read by every other stage
func domainObjectValue(obj int) domainValue {
	return domainTokenValue(domainToken(obj))
}
