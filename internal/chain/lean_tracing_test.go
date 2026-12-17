//go:build leanmodel

// The test here holds tracing.go's trace state to the Lean model in proof/,
// so it joins its namespace and reads the private fields of traceState.
//
//declscope:namespace tracing

package chain

import (
	"encoding/json"
	"testing"

	"github.com/mpyw/zerologlintctx/internal/leanmodel"
	"github.com/mpyw/zerologlintctx/internal/zerologapi"
)

// leanTraceMethod is a zerologapi.Method as proof/Main.lean takes it.
func leanTraceMethod(m zerologapi.Method) map[string]any {
	return map[string]any{
		"kind": leanKinds[m.Kind], "recv": leanTypes[m.Recv], "result": leanTypes[m.Result],
		"keeps": int(m.Keeps), "same": m.SameAsRecv, "source": int(m.Source),
	}
}

// leanTraceState is a traceState as proof/Main.lean takes it.
func leanTraceState(st traceState) map[string]any {
	return map[string]any{"typ": leanTypes[st.typ], "accepts": int(st.accepts)}
}

// TestTraceStateAgreesWithLean holds setsCtx and receiverState to the Lean
// model on every trace state and every combination of the fields of a
// method that they read. A method's Source and SameAsRecv go through all
// their values in turn, since receiverState must not read them.
func TestTraceStateAgreesWithLean(t *testing.T) {
	type input struct {
		st traceState
		m  zerologapi.Method
	}
	var inputs []input
	var requests []map[string]any
	n := 0
	for typ := range zerologapi.Type(4) {
		for accepts := range zerologapi.Sources(8) {
			for kind := range zerologapi.Kind(len(leanKinds)) {
				for recv := range zerologapi.Type(4) {
					for result := range zerologapi.Type(4) {
						for keeps := range zerologapi.Sources(8) {
							in := input{
								st: traceState{typ: typ, accepts: accepts},
								m: zerologapi.Method{
									Kind: kind, Recv: recv, Result: result, Keeps: keeps,
									SameAsRecv: n%2 == 0, Source: zerologapi.Sources(n % 8),
								},
							}
							n++
							inputs = append(inputs, in)
							requests = append(requests,
								map[string]any{"fn": "setsCtx", "st": leanTraceState(in.st), "m": leanTraceMethod(in.m)},
								map[string]any{"fn": "receiverState", "st": leanTraceState(in.st), "m": leanTraceMethod(in.m)})
						}
					}
				}
			}
		}
	}
	answers := leanmodel.Ask(t, requests)

	var (
		sets, followedSame, followedNarrowed, followedHandoff, followedEventFromLogger, notFollowed int
	)
	for i, in := range inputs {
		var wantSets bool
		if err := json.Unmarshal(answers[2*i], &wantSets); err != nil {
			t.Fatal(err)
		}
		if got := in.st.setsCtx(in.m); got != wantSets {
			t.Errorf("%+v.setsCtx(%+v) = %v, the Lean model says %v", in.st, in.m, got, wantSets)
		}
		if wantSets {
			sets++
		}

		var want struct {
			OK      bool   `json:"ok"`
			Typ     string `json:"typ"`
			Accepts int    `json:"accepts"`
		}
		if err := json.Unmarshal(answers[2*i+1], &want); err != nil {
			t.Fatal(err)
		}
		got, ok := in.st.receiverState(in.m)
		if ok != want.OK || (ok && (leanTypes[got.typ] != want.Typ || int(got.accepts) != want.Accepts)) {
			t.Errorf("%+v.receiverState(%+v) = %+v, %v, the Lean model says %+v", in.st, in.m, got, ok, want)
		}
		switch {
		case !ok:
			notFollowed++
		case in.m.Recv == in.st.typ && in.m.Kind == zerologapi.KindChain && in.m.Keeps != zerologapi.AllSources && got.accepts != in.st.accepts:
			followedNarrowed++
		case in.m.Recv == in.st.typ:
			followedSame++
		case in.st.typ == zerologapi.TypeEvent && in.m.Result == zerologapi.TypeLogger:
			followedEventFromLogger++
		default:
			followedHandoff++
		}
	}

	// A shape that is never generated is not tested.
	for name, n := range map[string]int{
		"a call that sets the context": sets, "a call followed in the same state": followedSame,
		"a chain call that narrows the sources": followedNarrowed,
		"a handoff of the traced type":          followedHandoff,
		"a Logger handed to an event":           followedEventFromLogger, "a call not followed": notFollowed,
	} {
		if n < 100 {
			t.Errorf("%d inputs were generated with %s, want at least 100", n, name)
		}
	}
}
