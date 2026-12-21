// Provenance: what context a value is known to carry.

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
	ProvEvent
	ProvContext
	ProvStored
	ProvFresh
	ProvDisabled
	ProvUnknown
)

// provGood is every provenance that carries the context.
//
//declscope:shared(test) // the property tests read good provenance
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
