//declscope:namespace transfer
package abstract

import (
	"go/types"
	"testing"

	"pgregory.net/rapid"

	"github.com/mpyw/zerologlintctx/internal/abstract/domain"
)

// transferTestLoggerType is zerolog.Logger as the domain
// names it, for objects a provenance write reaches.
func transferTestLoggerType() types.Type {
	pkg := types.NewPackage("github.com/rs/zerolog", "zerolog")
	return types.NewNamed(types.NewTypeName(0, pkg, "Logger", nil),
		types.NewStruct(nil, nil), nil)
}

// transferDrawValue draws a value over the test objects. A
// Logger value a run gives holds a token: the empty value is
// no run's, and a cell holding it is not a state the
// transfer makes.
func transferDrawValue(t *rapid.T, label string) domain.Value {
	var val domain.Value
	for _, token := range []domain.Token{domain.TokenUnknown, domain.TokenNil, 0, 1, 2} {
		if rapid.Bool().Draw(t, label+"Token") {
			val.AddToken(token)
		}
	}
	if len(val.Points.Tokens) == 0 {
		val.AddToken(0)
	}
	return val
}

// transferDrawState draws a state over the test objects'
// cells and provenances. Every cell is present, as a cell a
// load reaches is: an allocation initializes its cell, and
// an absent site cell is the path where it was not made
// yet, whose load is not asked here.
func transferDrawState(t *rapid.T, label string) *domain.State {
	st := domain.NewState()
	for obj := range 3 {
		st.Cells[domain.Cell{Obj: obj}] = transferDrawValue(t, label+"CellVal")
		if rapid.Bool().Draw(t, label+"Prov") {
			st.Prov[obj] = domain.Prov(rapid.IntRange(1, 127).Draw(t, label+"ProvVal"))
		}
	}
	return st
}

// transferStateBelow reports a ⊑ b, by the join.
func transferStateBelow(e *domain.ObjectTable, a, b *domain.State) bool {
	joined := a.Clone()
	joined.JoinInto(e, b, true)
	return joined.Equal(e, b)
}

func transferValueBelow(a, b domain.Value) bool {
	joined := a.Clone()
	joined.JoinInto(b.Clone())
	return joined.Equal(b)
}

// TestTransferMonotoneRapid is the transfer monotonicity
// the Lean proof takes as a condition, on the Go side, for
// the forms that are monotone by construction: a weak store,
// a load, and a provenance write that joins. A larger state
// and a larger stored value give a larger result, so
// iterating them reaches the least fixpoint. Strong updates
// are the non-monotone part docs/REDESIGN.md confines to
// cells written only in their function, and are not asked
// here.
func TestTransferMonotoneRapid(t *testing.T) {
	rapid.Check(t, func(t *rapid.T) {
		e := newFixpointEngine()
		loggerType := transferTestLoggerType()
		for obj := range 3 {
			e.NewObj(string(rune('a'+obj)), domain.Object{
				Kind: domain.ObjectCell, Typ: loggerType, Unknown: obj == 2,
			})
			// A cell in a state has its type recorded, by
			// the store or load that put it there.
			e.recordCellType(domain.Cell{Obj: obj}, loggerType)
		}
		ctx := &fixpointContext{e: e, writes: newFixpointWriteSet()}
		small := transferDrawState(t, "small")
		large := small.Clone()
		large.JoinInto(&e.ObjectTable, transferDrawState(t, "extra"), true)
		storedSmall := transferDrawValue(t, "storedSmall")
		storedLarge := storedSmall.Clone()
		storedLarge.JoinInto(transferDrawValue(t, "storedExtra"))

		// A weak store into one cell.
		cell := domain.Cell{Obj: 0}
		afterSmall, afterLarge := small.Clone(), large.Clone()
		ctx.writes = newFixpointWriteSet()
		ctx.transferStoreCell(afterSmall, cell, storedSmall, loggerType, false, true)
		ctx.writes = newFixpointWriteSet()
		ctx.transferStoreCell(afterLarge, cell, storedLarge, loggerType, false, true)
		if !transferStateBelow(&e.ObjectTable, afterSmall, afterLarge) {
			t.Fatal("a weak store is not monotone")
		}

		// A load of that cell, and of a may-alias cell.
		for _, loadCell := range []domain.Cell{cell, {Obj: 2}} {
			gotSmall := ctx.transferLoadCell(small.Clone(), loadCell, loggerType)
			gotLarge := ctx.transferLoadCell(large.Clone(), loadCell, loggerType)
			if !transferValueBelow(gotSmall, gotLarge) {
				t.Fatalf("a load of %v is not monotone", loadCell)
			}
		}

		// A provenance write that joins.
		provSmall := domain.Prov(rapid.IntRange(0, 127).Draw(t, "provSmall"))
		provLarge := provSmall | domain.Prov(rapid.IntRange(0, 127).Draw(t, "provExtra"))
		provAfterSmall, provAfterLarge := small.Clone(), large.Clone()
		ctx.writes = newFixpointWriteSet()
		ctx.transferWriteProv(provAfterSmall, 0, provSmall, false)
		ctx.writes = newFixpointWriteSet()
		ctx.transferWriteProv(provAfterLarge, 0, provLarge, false)
		if e.ProvOf(provAfterSmall, 0)&^e.ProvOf(provAfterLarge, 0) != 0 {
			t.Fatal("a joining provenance write is not monotone")
		}
	})
}
