//go:build leanmodel

package chain

import (
	"encoding/json"
	"math/rand/v2"
	"slices"
	"strconv"
	"testing"

	"github.com/mpyw/zerologlintctx/internal/leanmodel"
	"github.com/mpyw/zerologlintctx/internal/zerologapi"
)

// The names of verdict, zerologapi.Type and zerologapi.Kind in
// proof/Main.lean, in the order of their constants.
var (
	leanVerdicts = []string{"neutral", "yes", "no"}
	leanTypes    = []string{"none", "event", "logger", "context"}
	leanKinds    = []string{"other", "source", "handoff", "chain", "terminator", "directLog", "inPlaceUpdate"}
)

func leanVerdictNames(vs []verdict) []string {
	names := make([]string, len(vs))
	for i, v := range vs {
		names[i] = leanVerdicts[v]
	}
	return names
}

// verdictLists returns every list of verdicts of up to maxExhaustive
// verdicts, and random lists of up to maxRandom after them.
func verdictLists() [][]verdict {
	const maxExhaustive, maxRandom, randomLists = 5, 14, 3000
	lists := [][]verdict{nil}
	for n := 1; n <= maxExhaustive; n++ {
		for _, shorter := range lists {
			if len(shorter) != n-1 {
				continue
			}
			for v := range verdict(3) {
				lists = append(lists, append(slices.Clone(shorter), v))
			}
		}
	}
	rng := rand.New(rand.NewPCG(1, 2))
	for range randomLists {
		list := make([]verdict, rng.IntN(maxRandom+1))
		for i := range list {
			list[i] = verdict(rng.IntN(3))
		}
		lists = append(lists, list)
	}
	return lists
}

// TestVerdictMergeAgreesWithLean holds all, some and or to the Lean model on
// every list of up to five verdicts, and on random ones.
func TestVerdictMergeAgreesWithLean(t *testing.T) {
	lists := verdictLists()
	var requests []map[string]any
	for _, list := range lists {
		names := leanVerdictNames(list)
		requests = append(requests,
			map[string]any{"fn": "all", "verdicts": names},
			map[string]any{"fn": "some", "verdicts": names})
	}
	for first := range verdict(3) {
		for next := range verdict(3) {
			requests = append(requests, map[string]any{"fn": "or", "v": leanVerdicts[first], "next": leanVerdicts[next]})
		}
	}
	requests = append(requests,
		map[string]any{"fn": "verdictOf", "found": true},
		map[string]any{"fn": "verdictOf", "found": false})
	answers := leanmodel.Ask(t, requests)

	answer := func(i int) string {
		var s string
		if err := json.Unmarshal(answers[i], &s); err != nil {
			t.Fatal(err)
		}
		return s
	}
	// What each shape of input was generated, for the floors below.
	var (
		allResults, someResults       [3]int
		noBeforeYes, yesBeforeNo      int
		longNoTail, onlyNeutral       int
		duplicates, emptyLists, total int
	)
	for i, list := range lists {
		got := all(slices.Values(list))
		if want := answer(2 * i); leanVerdicts[got] != want {
			t.Errorf("all(%v) = %s, the Lean model says %s", leanVerdictNames(list), leanVerdicts[got], want)
		}
		allResults[got]++
		got = some(slices.Values(list))
		if want := answer(2*i + 1); leanVerdicts[got] != want {
			t.Errorf("some(%v) = %s, the Lean model says %s", leanVerdictNames(list), leanVerdicts[got], want)
		}
		someResults[got]++

		total++
		first := func(v verdict) int { return slices.Index(list, v) }
		switch {
		case len(list) == 0:
			emptyLists++
		case !slices.Contains(list, yes) && !slices.Contains(list, no):
			onlyNeutral++
		}
		if first(no) >= 0 && first(yes) >= 0 {
			if first(no) < first(yes) {
				noBeforeYes++
			} else {
				yesBeforeNo++
			}
		}
		if first(no) >= 0 && first(no) < len(list)-1 {
			longNoTail++
		}
		if slices.Contains(list, no) && slices.Contains(list[first(no)+1:], no) {
			duplicates++
		}
	}
	i := 2 * len(lists)
	for first := range verdict(3) {
		for next := range verdict(3) {
			called := false
			got := first.or(func() verdict {
				called = true
				return next
			})
			if want := answer(i); leanVerdicts[got] != want {
				t.Errorf("%s.or(%s) = %s, the Lean model says %s", leanVerdicts[first], leanVerdicts[next], leanVerdicts[got], want)
			}
			if called == (first == yes) {
				t.Errorf("%s.or called next: %v, but it is called unless v is yes", leanVerdicts[first], called)
			}
			i++
		}
	}
	for _, found := range []bool{true, false} {
		if got, want := verdictOf(found), answer(i); leanVerdicts[got] != want {
			t.Errorf("verdictOf(%v) = %s, the Lean model says %s", found, leanVerdicts[got], want)
		}
		i++
	}

	// A shape that is never generated is not tested.
	for v, name := range leanVerdicts {
		if allResults[v] < 100 || someResults[v] < 100 {
			t.Errorf("all answered %s %d times and some %d times, want at least 100 each", name, allResults[v], someResults[v])
		}
	}
	for name, n := range map[string]int{
		"no before yes": noBeforeYes, "yes before no": yesBeforeNo, "no with sources after it": longNoTail,
		"a no twice": duplicates, "only neutral": onlyNeutral, "empty": emptyLists,
	} {
		if n == 0 || (name != "empty" && n < 50) {
			t.Errorf("%d lists were generated with %s, want at least 50 (1 empty)", n, name)
		}
	}
	if total < 3000 {
		t.Errorf("%d lists were generated, want at least 3000", total)
	}
}

// leanMethod is a zerologapi.Method as proof/Main.lean takes it.
func leanMethod(m zerologapi.Method) map[string]any {
	return map[string]any{
		"kind": leanKinds[m.Kind], "recv": leanTypes[m.Recv], "result": leanTypes[m.Result],
		"keeps": int(m.Keeps), "same": m.SameAsRecv, "source": int(m.Source),
	}
}

// leanState is a traceState as proof/Main.lean takes it.
func leanState(st traceState) map[string]any {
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
								map[string]any{"fn": "setsCtx", "st": leanState(in.st), "m": leanMethod(in.m)},
								map[string]any{"fn": "receiverState", "st": leanState(in.st), "m": leanMethod(in.m)})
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

// leanGraph is a random graph for TestTraceMemoAgreesWithLean: node i is a
// leaf with verdict leaves[i], or, when edges[i] is not nil, a Phi of the
// nodes it names, which may lead back to it. A Phi of none is not nil.
type leanGraph struct {
	leaves []verdict
	edges  [][]int
}

func (g leanGraph) name(i int) string { return "n" + strconv.Itoa(i) }

// isLeaf reports whether node i is a leaf.
func (g leanGraph) isLeaf(i int) bool { return g.edges[i] == nil }

// request is the graph as proof/Main.lean takes it.
func (g leanGraph) request() map[string]any {
	nodes := make([]map[string]any, len(g.edges))
	for i := range g.edges {
		if g.isLeaf(i) {
			nodes[i] = map[string]any{"kind": "leaf", "verdict": leanVerdicts[g.leaves[i]]}
		} else {
			nodes[i] = map[string]any{"kind": "phi", "edges": g.edges[i]}
		}
	}
	return map[string]any{"fn": "traceGraph", "nodes": nodes}
}

// memoGraph is the graph as memo_test.go traces it.
func (g leanGraph) memoGraph() *memoGraph {
	edges, leaves := map[string][]string{}, map[string]verdict{}
	for i := range g.edges {
		if g.isLeaf(i) {
			leaves[g.name(i)] = g.leaves[i]
			continue
		}
		edges[g.name(i)] = []string{}
		for _, to := range g.edges[i] {
			edges[g.name(i)] = append(edges[g.name(i)], g.name(to))
		}
	}
	return newMemoGraph(edges, leaves)
}

// reaches returns, for each node, the nodes it reaches by any walk,
// itself included.
func (g leanGraph) reaches() [][]bool {
	n := len(g.edges)
	reach := make([][]bool, n)
	for i := range reach {
		reach[i] = make([]bool, n)
		reach[i][i] = true
	}
	for changed := true; changed; {
		changed = false
		for i := range n {
			for _, to := range g.edges[i] {
				for k := range n {
					if reach[to][k] && !reach[i][k] {
						reach[i][k] = true
						changed = true
					}
				}
			}
		}
	}
	return reach
}

// randomLeanGraph returns a graph of up to ten nodes, made of leaves and
// Phis that point anywhere, as the edges of a loop do.
func randomLeanGraph(rng *rand.Rand) leanGraph {
	n := 1 + rng.IntN(10)
	g := leanGraph{leaves: make([]verdict, n), edges: make([][]int, n)}
	for i := range n {
		if rng.IntN(10) < 3 {
			g.leaves[i] = verdict(rng.IntN(3))
			continue
		}
		g.edges[i] = []int{}
		for range rng.IntN(5) {
			g.edges[i] = append(g.edges[i], rng.IntN(n))
		}
	}
	return g
}

// TestTraceMemoAgreesWithLean holds traceMemo to the Lean model of a trace
// in progress being neutral, which proof/ZerologLintCtx/Cycle.lean proves
// answers from every source a node can reach, whatever the loops and the
// order. Every node of each graph is traced, in a random order, through one
// memo, and again in another.
func TestTraceMemoAgreesWithLean(t *testing.T) {
	const graphCount = 4000
	rng := rand.New(rand.NewPCG(3, 4))
	graphs := make([]leanGraph, graphCount)
	requests := make([]map[string]any, graphCount)
	for i := range graphs {
		graphs[i] = randomLeanGraph(rng)
		requests[i] = graphs[i].request()
	}
	answers := leanmodel.Ask(t, requests)

	var (
		cyclic, selfLoop, emptyPhi, retraced, sharedSource int
		verdicts                                           [3]int
	)
	for i, g := range graphs {
		var want []string
		if err := json.Unmarshal(answers[i], &want); err != nil {
			t.Fatal(err)
		}
		mg := g.memoGraph()
		order := rng.Perm(len(want))
		for pass := range 2 {
			if pass == 1 {
				slices.Reverse(order)
			}
			for _, node := range order {
				if got := mg.trace(g.name(node)); leanVerdicts[got] != want[node] {
					t.Errorf("graph %d, node %d, pass %d: trace = %s, the Lean model says %s; leaves %v, edges %v",
						i, node, pass, leanVerdicts[got], want[node], g.leaves, g.edges)
				}
				if len(mg.memo.frames) != 0 {
					t.Errorf("graph %d: frames %v left after tracing node %d", i, mg.memo.frames, node)
				}
			}
		}

		reach := g.reaches()
		isCyclic, isShared := false, false
		for x := range g.edges {
			for _, to := range g.edges[x] {
				isCyclic = isCyclic || reach[to][x]
				if to == x {
					selfLoop++
				}
			}
			if !g.isLeaf(x) && len(g.edges[x]) == 0 {
				emptyPhi++
			}
			// A node that two edges of another lead to
			seen := map[int]bool{}
			for _, to := range g.edges[x] {
				for k := range g.edges {
					if reach[to][k] && !g.isLeaf(k) {
						isShared = isShared || seen[k]
						seen[k] = true
					}
				}
			}
			if mg.calls[g.name(x)] > 1 {
				retraced++
			}
			verdicts[slices.Index(leanVerdicts, want[x])]++
		}
		if isCyclic {
			cyclic++
		}
		if isShared {
			sharedSource++
		}
	}

	// A shape that is never generated is not tested.
	for name, n := range map[string]int{
		"a cycle": cyclic, "a Phi of itself": selfLoop, "a Phi of no edge": emptyPhi,
		"a node traced again, once the frame it depended on was done": retraced,
		"a Phi reached by two paths from one node":                    sharedSource,
		"a node that is neutral":                                      verdicts[neutral],
		"a node that is yes":                                          verdicts[yes],
		"a node that is no":                                           verdicts[no],
	} {
		if n < 300 {
			t.Errorf("%d graphs or nodes were generated with %s, want at least 300", n, name)
		}
	}
}
