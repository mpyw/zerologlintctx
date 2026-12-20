package abstract

import (
	"testing"

	"github.com/mpyw/zerologlintctx/internal/zerologapi"
)

// domainTestValues is a spread of domain values for the lattice laws:
// bottom, token sets, freshness, fields and constants.
func domainTestValues() []domainValue {
	field := domainObjectValue(3)
	return []domainValue{
		domainBottomValue(),
		{},
		domainTokenValue(domainTokenNil),
		domainTokenValue(domainTokenUnknown),
		domainObjectValue(1),
		{points: domainPointsTo{tokens: []domainToken{domainTokenNil, 1, 2}}, fresh: domainFreshOnly},
		{points: domainPointsTo{tokens: []domainToken{2, 5}}, fresh: domainOtherOnly},
		{fields: map[int]*domainValue{0: &field}},
		{points: domainPointsTo{tokens: []domainToken{1}}, fields: map[int]*domainValue{1: &field}, fresh: domainFreshOnly | domainOtherOnly},
	}
}

func domainJoinValues(a, b domainValue) domainValue {
	out := a.clone()
	out.joinInto(b.clone())
	return out
}

// TestDomainValueLatticeLaws checks join is commutative,
// associative and idempotent, with bottom as identity: the
// soundness argument and the fixpoint both rest on it.
func TestDomainValueLatticeLaws(t *testing.T) {
	values := domainTestValues()
	bottom := domainBottomValue()
	for _, a := range values {
		if got := domainJoinValues(a, a); !got.equal(a) && !a.bottom {
			t.Errorf("join(%v, itself) = %v, want itself", a, got)
		}
		if got := domainJoinValues(bottom, a); !got.equal(a) {
			t.Errorf("join(bottom, %v) = %v, want %v", a, got, a)
		}
		if got := domainJoinValues(a, bottom); !got.equal(a) {
			t.Errorf("join(%v, bottom) = %v, want %v", a, got, a)
		}
		for _, b := range values {
			if ab, ba := domainJoinValues(a, b), domainJoinValues(b, a); !ab.equal(ba) {
				t.Errorf("join(%v, %v) = %v, join(%v, %v) = %v", a, b, ab, b, a, ba)
			}
			// Monotonicity: a is below a join b.
			if got := domainJoinValues(a, domainJoinValues(a, b)); !got.equal(domainJoinValues(a, b)) {
				t.Errorf("%v is not below its join with %v", a, b)
			}
			for _, c := range values {
				left := domainJoinValues(domainJoinValues(a, b), c)
				right := domainJoinValues(a, domainJoinValues(b, c))
				if !left.equal(right) {
					t.Errorf("join is not associative on %v, %v, %v: %v vs %v", a, b, c, left, right)
				}
			}
		}
	}
}

// TestDomainProvEnumeration enumerates every provenance set:
// mustHaveContext holds exactly for the non-empty subsets of the
// good provenances, and domainKeepsProv keeps only what it is
// told to keep, turning the rest into none.
func TestDomainProvEnumeration(t *testing.T) {
	for p := domainProv(0); p < 1<<7; p++ {
		want := p != 0 && p&^domainProvGood == 0
		if got := p.mustHaveContext(); got != want {
			t.Errorf("domainProv(%b).mustHaveContext() = %v, want %v", p, got, want)
		}
		for _, keeps := range []zerologapi.Sources{
			0,
			zerologapi.SourceEvent,
			zerologapi.SourceContext,
			zerologapi.SourceStored,
			zerologapi.SourceEvent | zerologapi.SourceContext | zerologapi.SourceStored,
		} {
			out := domainKeepsProv(p, keeps)
			if out&domainProvFresh != 0 || out&domainProvUnknown != 0 {
				t.Errorf("domainKeepsProv(%b, %v) = %b keeps fresh or unknown", p, keeps, out)
			}
			if keeps&zerologapi.SourceEvent == 0 && out&domainProvEvent != 0 {
				t.Errorf("domainKeepsProv(%b, %v) = %b keeps event", p, keeps, out)
			}
			if keeps&zerologapi.SourceContext == 0 && out&domainProvContext != 0 {
				t.Errorf("domainKeepsProv(%b, %v) = %b keeps context", p, keeps, out)
			}
			if keeps&zerologapi.SourceStored == 0 && out&domainProvStored != 0 {
				t.Errorf("domainKeepsProv(%b, %v) = %b keeps stored", p, keeps, out)
			}
			if p&domainProvDisabled != 0 && out&domainProvDisabled == 0 {
				t.Errorf("domainKeepsProv(%b, %v) = %b drops disabled", p, keeps, out)
			}
		}
	}
}

// TestDomainStateJoinLaws checks the state join is idempotent
// and bottom is its identity, on states with cells, provenance,
// concurrent objects and weak writes.
func TestDomainStateJoinLaws(t *testing.T) {
	e := newFixpointEngine()
	mk := func() *domainState {
		st := domainNewState()
		st.cells[domainCell{obj: 1}] = domainObjectValue(2)
		st.prov[1] = domainProvContext
		st.concurrent[2] = true
		st.domainWeakCellWrite(domainWeakKey{typeKey: "T"}, 1, domainObjectValue(3))
		st.domainWeakProvWrite("T", 1, domainProvFresh)
		return st
	}
	a, b := mk(), mk()
	if a.joinInto(e, b, false) {
		t.Error("joining a state into an equal state changed it")
	}
	bottom := domainBottomState()
	if bottom.joinInto(e, mk(), false) != true {
		t.Error("joining into bottom did not change it")
	}
	c := mk()
	if c.joinInto(e, domainBottomState(), false) {
		t.Error("joining bottom changed the state")
	}
}
