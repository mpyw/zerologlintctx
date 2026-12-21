package domain

import (
	"testing"

	"pgregory.net/rapid"

	"github.com/mpyw/zerologlintctx/internal/zerologapi"
)

// domainTestValues is a spread of domain values for the lattice laws:
// bottom, token sets, freshness, fields and constants.
func domainTestValues() []Value {
	field := ObjectValue(3)
	return []Value{
		BottomValue(),
		{},
		TokenValue(TokenNil),
		TokenValue(TokenUnknown),
		ObjectValue(1),
		{Points: PointsTo{Tokens: []Token{TokenNil, 1, 2}}, Fresh: FreshOnly},
		{Points: PointsTo{Tokens: []Token{2, 5}}, Fresh: OtherOnly},
		{Fields: map[int]*Value{0: &field}},
		{Points: PointsTo{Tokens: []Token{1}}, Fields: map[int]*Value{1: &field}, Fresh: FreshOnly | OtherOnly},
	}
}

func domainJoinValues(a, b Value) Value {
	out := a.Clone()
	out.JoinInto(b.Clone())
	return out
}

// TestValueLatticeLaws checks join is commutative,
// associative and idempotent, with bottom as identity: the
// soundness argument and the fixpoint both rest on it.
func TestValueLatticeLaws(t *testing.T) {
	values := domainTestValues()
	bottom := BottomValue()
	for _, a := range values {
		if got := domainJoinValues(a, a); !got.Equal(a) && !a.Bottom {
			t.Errorf("join(%v, itself) = %v, want itself", a, got)
		}
		if got := domainJoinValues(bottom, a); !got.Equal(a) {
			t.Errorf("join(bottom, %v) = %v, want %v", a, got, a)
		}
		if got := domainJoinValues(a, bottom); !got.Equal(a) {
			t.Errorf("join(%v, bottom) = %v, want %v", a, got, a)
		}
		for _, b := range values {
			if ab, ba := domainJoinValues(a, b), domainJoinValues(b, a); !ab.Equal(ba) {
				t.Errorf("join(%v, %v) = %v, join(%v, %v) = %v", a, b, ab, b, a, ba)
			}
			// Monotonicity: a is below a join b.
			if got := domainJoinValues(a, domainJoinValues(a, b)); !got.Equal(domainJoinValues(a, b)) {
				t.Errorf("%v is not below its join with %v", a, b)
			}
			for _, c := range values {
				left := domainJoinValues(domainJoinValues(a, b), c)
				right := domainJoinValues(a, domainJoinValues(b, c))
				if !left.Equal(right) {
					t.Errorf("join is not associative on %v, %v, %v: %v vs %v", a, b, c, left, right)
				}
			}
		}
	}
}

// TestProvEnumeration enumerates every provenance set:
// MustHaveContext holds exactly for the non-empty subsets of the
// good provenances, and KeepsProv keeps only what it is
// told to keep, turning the rest into none.
func TestProvEnumeration(t *testing.T) {
	for p := Prov(0); p < 1<<7; p++ {
		want := p != 0 && p&^provGood == 0
		if got := p.MustHaveContext(); got != want {
			t.Errorf("Prov(%b).MustHaveContext() = %v, want %v", p, got, want)
		}
		for _, keeps := range []zerologapi.Sources{
			0,
			zerologapi.SourceEvent,
			zerologapi.SourceContext,
			zerologapi.SourceStored,
			zerologapi.SourceEvent | zerologapi.SourceContext | zerologapi.SourceStored,
		} {
			out := KeepsProv(p, keeps)
			if out&ProvFresh != 0 || out&ProvUnknown != 0 {
				t.Errorf("KeepsProv(%b, %v) = %b keeps fresh or unknown", p, keeps, out)
			}
			if keeps&zerologapi.SourceEvent == 0 && out&ProvEvent != 0 {
				t.Errorf("KeepsProv(%b, %v) = %b keeps event", p, keeps, out)
			}
			if keeps&zerologapi.SourceContext == 0 && out&ProvContext != 0 {
				t.Errorf("KeepsProv(%b, %v) = %b keeps context", p, keeps, out)
			}
			if keeps&zerologapi.SourceStored == 0 && out&ProvStored != 0 {
				t.Errorf("KeepsProv(%b, %v) = %b keeps stored", p, keeps, out)
			}
			if p&ProvDisabled != 0 && out&ProvDisabled == 0 {
				t.Errorf("KeepsProv(%b, %v) = %b drops disabled", p, keeps, out)
			}
		}
	}
}

// TestStateJoinLaws checks the state join is idempotent
// and bottom is its identity, on states with cells, provenance,
// concurrent objects and weak writes.
func TestStateJoinLaws(t *testing.T) {
	table := NewObjectTable()
	e := &table
	mk := func() *State {
		st := NewState()
		st.Cells[Cell{Obj: 1}] = ObjectValue(2)
		st.Prov[1] = ProvContext
		st.Concurrent[2] = true
		st.WeakCellWrite(WeakKey{TypeKey: "T"}, 1, ObjectValue(3))
		st.WeakProvWrite("T", 1, ProvFresh)
		return st
	}
	a, b := mk(), mk()
	if a.JoinInto(e, b, false) {
		t.Error("joining a state into an Equal state changed it")
	}
	bottom := BottomState()
	if bottom.JoinInto(e, mk(), false) != true {
		t.Error("joining into bottom did not change it")
	}
	c := mk()
	if c.JoinInto(e, BottomState(), false) {
		t.Error("joining bottom changed the state")
	}
}

// TestMustAliasDroppedByWrite checks a place alias is dropped
// by a write to a cell it names — the place itself or the
// place its value was read from, and a may-alias cell of
// either — and kept by a write elsewhere.
func TestMustAliasDroppedByWrite(t *testing.T) {
	table := NewObjectTable()
	e := &table
	// Two unknown objects of one type may alias; a site object
	// of the same type may alias either.
	box := e.OriginObj("box", nil, true, nil, 0)
	other := e.OriginObj("other", nil, true, nil, 0)
	place := Cell{Obj: box, Path: "0"}
	source := Cell{Obj: other, Path: "0"}
	mk := func() *State {
		st := NewState()
		st.SetMustAlias("box*.0", "other*.0", []Cell{place, source})
		return st
	}
	for _, tc := range []struct {
		name  string
		write Cell
		kept  bool
	}{
		{"the place", place, false},
		{"the source place", source, false},
		{"a may-alias cell", Cell{Obj: other, Path: "0"}, false},
		{"another field", Cell{Obj: box, Path: "1"}, true},
	} {
		st := mk()
		e.DropMustAliases(st, []Cell{tc.write})
		if _, ok := st.MustAlias["box*.0"]; ok != tc.kept {
			t.Errorf("%s: alias kept = %v, want %v", tc.name, ok, tc.kept)
		}
		if tc.kept && st.MustResolve("box*.0") != "other*.0" {
			t.Errorf("%s: resolve = %q, want other*.0", tc.name, st.MustResolve("box*.0"))
		}
	}
}

// domainDrawValue draws a domain value: a token set over a few
// objects, a freshness, and sometimes a field.
func domainDrawValue(t *rapid.T, label string) Value {
	var val Value
	for _, token := range []Token{TokenUnknown, TokenNil, 0, 1, 2, 3} {
		if rapid.Bool().Draw(t, label+"Token") {
			val.AddToken(token)
		}
	}
	val.Fresh = Freshness(rapid.IntRange(0, 3).Draw(t, label+"Fresh"))
	if rapid.Bool().Draw(t, label+"Field") {
		field := ObjectValue(rapid.IntRange(0, 3).Draw(t, label+"FieldObj"))
		val.Fields = map[int]*Value{0: &field}
	}
	return val
}

// domainValueBelow reports a ⊑ b, by the join.
func domainValueBelow(a, b Value) bool {
	return domainJoinValues(a, b).Equal(b)
}

// TestValueJoinMonotoneRapid is the monotonicity the
// fixpoint rests on, over generated values: a join grows
// each side, and joining a larger value gives a larger
// result. KeepsProv is monotone in the provenance it keeps
// from, and MustHaveContext only falls as provenance grows.
func TestValueJoinMonotoneRapid(t *testing.T) {
	rapid.Check(t, func(t *rapid.T) {
		a := domainDrawValue(t, "a")
		b := domainDrawValue(t, "b")
		c := domainDrawValue(t, "c")
		ab := domainJoinValues(a, b)
		if !domainValueBelow(a, ab) || !domainValueBelow(b, ab) {
			t.Fatalf("join(%v, %v) = %v is not above both", a, b, ab)
		}
		if !domainValueBelow(domainJoinValues(a, c), domainJoinValues(ab, c)) {
			t.Fatalf("join is not monotone: a=%v b=%v c=%v", a, b, c)
		}
		// A provenance a run gives is non-empty: 0 is the
		// absent entry, read as the object's default where
		// a verdict asks, and KeepsProv of it is none.
		p := Prov(rapid.IntRange(1, 127).Draw(t, "p"))
		q := p | Prov(rapid.IntRange(0, 127).Draw(t, "q"))
		for _, keeps := range []zerologapi.Sources{
			0, zerologapi.SourceEvent, zerologapi.SourceContext,
			zerologapi.SourceStored,
			zerologapi.SourceEvent | zerologapi.SourceContext | zerologapi.SourceStored,
		} {
			if KeepsProv(p, keeps)&^KeepsProv(q, keeps) != 0 {
				t.Fatalf("KeepsProv(%b) is not below KeepsProv(%b)", p, q)
			}
		}
		if q.MustHaveContext() && !p.MustHaveContext() && p != 0 {
			t.Fatalf("MustHaveContext rose from %b to %b", p, q)
		}
	})
}

// domainDrawState draws a state over three objects: cells,
// provenances, concurrent objects and weak writes. It holds
// no must-write fact: facts intersect at a join, so the
// state order there is the other way, and their laws are
// TestMustAliasDroppedByWrite's and the fixtures'.
func domainDrawState(t *rapid.T, label string) *State {
	st := NewState()
	for obj := range 3 {
		for _, path := range []string{"", "0"} {
			if rapid.Bool().Draw(t, label+"Cell") {
				st.Cells[Cell{Obj: obj, Path: path}] = domainDrawValue(t, label+"CellVal")
			}
		}
		if rapid.Bool().Draw(t, label+"Prov") {
			st.Prov[obj] = Prov(rapid.IntRange(1, 127).Draw(t, label+"ProvVal"))
		}
		if rapid.Bool().Draw(t, label+"Concurrent") {
			st.Concurrent[obj] = true
		}
		if rapid.Bool().Draw(t, label+"WeakCell") {
			st.WeakCellWrite(WeakKey{TypeKey: "T"}, obj, domainDrawValue(t, label+"WeakCellVal"))
		}
		if rapid.Bool().Draw(t, label+"WeakProv") {
			st.WeakProvWrite("T", obj, Prov(rapid.IntRange(1, 127).Draw(t, label+"WeakProvVal")))
		}
	}
	return st
}

// domainStateBelow reports a ⊑ b, by the join.
func domainStateBelow(e *ObjectTable, a, b *State) bool {
	joined := a.Clone()
	joined.JoinInto(e, b, true)
	return joined.Equal(e, b)
}

func domainJoinStates(e *ObjectTable, a, b *State) *State {
	joined := a.Clone()
	joined.JoinInto(e, b, true)
	return joined
}

// TestStateJoinMonotoneRapid is the state join's laws over
// generated states: commutative, idempotent, and monotone,
// so iterating the transfer to stability reaches the least
// fixpoint the soundness argument names.
func TestStateJoinMonotoneRapid(t *testing.T) {
	table := NewObjectTable()
	e := &table
	for obj := range 3 {
		e.NewObj(string(rune('a'+obj)), Object{Kind: ObjectCell})
	}
	rapid.Check(t, func(t *rapid.T) {
		a := domainDrawState(t, "a")
		b := domainDrawState(t, "b")
		c := domainDrawState(t, "c")
		ab, ba := domainJoinStates(e, a, b), domainJoinStates(e, b, a)
		if !domainStateBelow(e, ab, ba) || !domainStateBelow(e, ba, ab) {
			t.Fatal("state join is not commutative")
		}
		if !domainStateBelow(e, a, ab) || !domainStateBelow(e, ab, domainJoinStates(e, ab, ab)) ||
			!domainStateBelow(e, domainJoinStates(e, ab, ab), ab) {
			t.Fatal("state join is not idempotent or not above its sides")
		}
		if !domainStateBelow(e, domainJoinStates(e, a, c), domainJoinStates(e, ab, c)) {
			t.Fatal("state join is not monotone")
		}
	})
}
