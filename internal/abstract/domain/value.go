// Package abstract is the forward abstract interpretation of
// docs/REDESIGN.md (#454), behind the analyzer's -abstract flag. It
// imports zerologapi for what a zerolog call does, and nothing of
// internal/chain or internal/ssaflow: the state, the transfer of each
// instruction form, the fixpoint over blocks and summaries, and the
// verdict at a terminator are the domain of the redesign, as pinned
// by its prototype decisions.
//
//declscope:namespace domain
package domain

import (
	"github.com/mpyw/zerologlintctx/internal/zerologapi"
)

// Prov is a set of provenances of an abstract event or Logger Object:
// where its context may have come from. An Object must have context
// when its set is a non-empty subset of {event, context, stored}.
type Prov uint16

// The provenances.
const (
	ProvNone Prov = 1 << iota
	//declscope:private
	ProvEvent
	//declscope:private
	ProvContext
	//declscope:private
	ProvStored
	ProvFresh
	ProvDisabled
	ProvUnknown
)

// provGood is every provenance that carries the context.
const provGood = ProvEvent | ProvContext | ProvStored

// MustHaveContext reports whether every provenance in p carries the
// context. The empty set is bottom and does not count.
func (p Prov) MustHaveContext() bool {
	return p != 0 && p&^provGood == 0
}

// SourceProv is the provenance a KindSource call with source s sets,
// given the freshness of its argument: fresh only when the argument
// must be fresh.
func SourceProv(s zerologapi.Sources, fresh Freshness) Prov {
	if fresh == FreshOnly {
		return ProvFresh
	}
	switch s {
	case zerologapi.SourceEvent:
		return ProvEvent
	case zerologapi.SourceContext:
		return ProvContext
	case zerologapi.SourceStored:
		return ProvStored
	}
	return ProvUnknown
}

// KeepsProv filters p to the sources keeps names, turning the rest
// into none, as a chain or handoff call does.
func KeepsProv(p Prov, keeps zerologapi.Sources) Prov {
	var out Prov
	if keeps&zerologapi.SourceEvent != 0 && p&ProvEvent != 0 {
		out |= ProvEvent
	}
	if keeps&zerologapi.SourceContext != 0 && p&ProvContext != 0 {
		out |= ProvContext
	}
	if keeps&zerologapi.SourceStored != 0 && p&ProvStored != 0 {
		out |= ProvStored
	}
	if p&ProvDisabled != 0 {
		out |= ProvDisabled
	}
	if p&^(out|ProvDisabled) != 0 {
		// A provenance the call does not keep becomes none: the
		// value made from it logs Without the context the dropped
		// provenance carried.
		out |= ProvNone
	}
	if p == 0 {
		out = ProvNone
	}
	return out
}

// Freshness is the freshness of a context value: fresh,
// other, or both, joined by union.
type Freshness uint8

const (
	FreshOnly Freshness = 1 << iota
	OtherOnly
)

// Token is one token of a points-to set: an abstract object
// by its index, or one of the two tokens that are not objects.
type Token int

const (
	TokenNil     Token = -1
	TokenUnknown Token = -2
)

// object is the abstract object t names, and whether it names one.
func (t Token) Object() (int, bool) {
	return int(t), t >= 0
}

// PointsTo is the points-to part of an abstract value: a
// sorted set of tokens, shared between copies, so a join that
// grows it makes a new slice. A set naming more objects than the
// cap collapses to the unknown token, keeping nil, and the
// collapse is sticky under join, so which objects arrived first
// does not reach the verdict.
type PointsTo struct {
	Tokens []Token
	//
	//declscope:private
	Collapsed bool
}

// has reports whether p may hold token t.
func (p PointsTo) Has(t Token) bool {
	for _, token := range p.Tokens {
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
func (p *PointsTo) Add(t Token) {
	if p.Collapsed {
		if t == TokenNil && !p.Has(t) {
			p.Tokens = []Token{TokenNil, TokenUnknown}
		}
		return
	}
	if p.Has(t) {
		return
	}
	if t >= 0 && len(p.Tokens) >= 64 {
		tokens := []Token{TokenUnknown}
		if p.Has(TokenNil) {
			tokens = []Token{TokenNil, TokenUnknown}
		}
		p.Tokens = tokens
		p.Collapsed = true
		return
	}
	tokens := make([]Token, 0, len(p.Tokens)+1)
	inserted := false
	for _, token := range p.Tokens {
		if !inserted && t < token {
			tokens = append(tokens, t)
			inserted = true
		}
		tokens = append(tokens, token)
	}
	if !inserted {
		tokens = append(tokens, t)
	}
	p.Tokens = tokens
}

// Without is p with token t removed.
func (p PointsTo) Without(t Token) PointsTo {
	if !p.Has(t) {
		return p
	}
	tokens := make([]Token, 0, len(p.Tokens)-1)
	for _, token := range p.Tokens {
		if token != t {
			tokens = append(tokens, token)
		}
	}
	p.Tokens = tokens
	return p
}

// JoinInto joins o into p and reports whether p changed. Both
// sets are sorted, so one merge pass decides it, with no
// allocation when o is already held.
func (p *PointsTo) JoinInto(o PointsTo) bool {
	if o.Collapsed && !p.Collapsed {
		p.Collapsed = true
		p.Tokens = []Token{TokenUnknown}
		if o.Has(TokenNil) {
			p.Tokens = []Token{TokenNil, TokenUnknown}
		}
		return true
	}
	if p.Collapsed {
		if o.Has(TokenNil) && !p.Has(TokenNil) {
			p.Tokens = []Token{TokenNil, TokenUnknown}
			return true
		}
		return false
	}
	// Is o already held?
	i := 0
	held := true
	for _, t := range o.Tokens {
		for i < len(p.Tokens) && p.Tokens[i] < t {
			i++
		}
		if i >= len(p.Tokens) || p.Tokens[i] != t {
			held = false
			break
		}
	}
	if held {
		return false
	}
	merged := make([]Token, 0, len(p.Tokens)+len(o.Tokens))
	a, b := 0, 0
	for a < len(p.Tokens) && b < len(o.Tokens) {
		switch {
		case p.Tokens[a] < o.Tokens[b]:
			merged = append(merged, p.Tokens[a])
			a++
		case p.Tokens[a] > o.Tokens[b]:
			merged = append(merged, o.Tokens[b])
			b++
		default:
			merged = append(merged, p.Tokens[a])
			a++
			b++
		}
	}
	merged = append(merged, p.Tokens[a:]...)
	merged = append(merged, o.Tokens[b:]...)
	if len(merged) > 64 && merged[len(merged)-65] >= 0 {
		p.Tokens = []Token{TokenUnknown}
		if merged[0] == TokenNil {
			p.Tokens = []Token{TokenNil, TokenUnknown}
		}
		p.Collapsed = true
		return true
	}
	p.Tokens = merged
	return true
}

// Equal reports whether p and o are the same points-to set.
func (p PointsTo) Equal(o PointsTo) bool {
	if p.Collapsed != o.Collapsed || len(p.Tokens) != len(o.Tokens) {
		return false
	}
	for i, t := range p.Tokens {
		if o.Tokens[i] != t {
			return false
		}
	}
	return true
}

// Const is the flat constant lattice of an abstract value:
// one constant when every run gives the same one, and nothing
// when they may differ. It is outside the domain the verdict
// reads; it folds branches and indexes. A value holds it by
// pointer, nil for no constant: most values hold none, and the
// constant inline would pad every value the state copies.
type Const struct {
	Str string
	Num int64
}

// Value is an abstract value: its points-to set, the
// freshness of a context value, the fields of a struct, array or
// tuple value, and a constant. The field map is shared between
// copies; a join that grows a field copies it, so a value can be
// copied by copying the struct.
type Value struct {
	Points   PointsTo
	Fields   map[int]*Value
	Constant *Const
	Fresh    Freshness
	//
	//declscope:private
	Bottom bool
}

// Clone returns a copy of v. The token slice and the field map are
// shared; JoinInto copies either before it grows it.
func (v Value) Clone() Value {
	return v
}

// IsBottom reports whether v is the value no run gives.
func (v Value) IsBottom() bool {
	return v.Bottom
}

// HasToken reports whether v may hold token t.
func (v Value) HasToken(t Token) bool {
	return v.Points.Has(t)
}

// AddToken adds token t to v, in place on a copy the caller owns.
func (v *Value) AddToken(t Token) {
	v.Bottom = false
	v.Points.Add(t)
}

// WithoutToken is v with token t removed.
func (v Value) WithoutToken(t Token) Value {
	v.Points = v.Points.Without(t)
	return v
}

// JoinInto joins o into v, in place on a copy the caller owns, and
// reports whether v changed: the join of each part of the value.
func (v *Value) JoinInto(o Value) bool {
	if o.Bottom {
		return false
	}
	if v.Bottom {
		*v = o
		return true
	}
	if v.SameIdentity(o) {
		return false
	}
	changed := v.Points.JoinInto(o.Points)
	if v.Fresh|o.Fresh != v.Fresh {
		v.Fresh |= o.Fresh
		changed = true
	}
	// The field map is shared with the copies of v, so a join
	// that grows a field copies it once, however many fields grow.
	var fields map[int]*Value
	for i, f := range o.Fields {
		cur, ok := v.Fields[i]
		joined := Value{}
		if ok {
			joined = *cur
			if !joined.JoinInto(*f) {
				continue
			}
		} else {
			joined = *f
		}
		if fields == nil {
			fields = make(map[int]*Value, len(v.Fields)+len(o.Fields))
			for j, g := range v.Fields {
				fields[j] = g
			}
		}
		c := joined
		fields[i] = &c
		changed = true
	}
	if fields != nil {
		v.Fields = fields
	}
	if v.Constant != nil && (o.Constant == nil || o.Constant.Str != v.Constant.Str) {
		// Two different constants, or a constant and no
		// constant, join to no constant.
		v.Constant = nil
		changed = true
	}
	return changed
}

// SameIdentity reports whether v and o are copies of one value:
// the same token slice, freshness, constant and field values, by
// identity rather than by walking them. A state Clone shares all
// of these, so a join of a cloned state with the state it came
// from — the common join at a block edge — decides each value
// here instead of merging its token set and fields again.
func (v Value) SameIdentity(o Value) bool {
	if v.Fresh != o.Fresh || v.Constant != o.Constant ||
		v.Points.Collapsed != o.Points.Collapsed ||
		len(v.Points.Tokens) != len(o.Points.Tokens) ||
		len(v.Fields) != len(o.Fields) {
		return false
	}
	if len(v.Points.Tokens) > 0 &&
		&v.Points.Tokens[0] != &o.Points.Tokens[0] {
		return false
	}
	if len(v.Fields) == 0 {
		return true
	}
	for i, f := range v.Fields {
		if o.Fields[i] != f {
			return false
		}
	}
	return true
}

// BottomValue is the value no run gives: the identity of join.
func BottomValue() Value {
	return Value{Bottom: true}
}

// Equal reports whether v and o are the same abstract value.
func (v Value) Equal(o Value) bool {
	if v.Bottom != o.Bottom || !v.Points.Equal(o.Points) || v.Fresh != o.Fresh ||
		(v.Constant == nil) != (o.Constant == nil) ||
		v.Constant != nil && *v.Constant != *o.Constant ||
		len(v.Fields) != len(o.Fields) {
		return false
	}
	for i, f := range v.Fields {
		g, ok := o.Fields[i]
		if !ok || !f.Equal(*g) {
			return false
		}
	}
	return true
}

// TokenValue is the value holding only token t.
func TokenValue(t Token) Value {
	return Value{Points: PointsTo{Tokens: []Token{t}}}
}

// ObjectValue is the value holding only object obj.
func ObjectValue(obj int) Value {
	return TokenValue(Token(obj))
}
