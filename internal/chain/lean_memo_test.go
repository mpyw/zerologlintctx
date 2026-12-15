//go:build leanmodel

// The test here holds memo.go's traceMemo to the Lean model in proof/, so it
// joins its namespace and traces through memo_test.go's memoGraph.
//
//declscope:namespace memo

package chain

import (
	"encoding/json"
	"math/rand/v2"
	"slices"
	"strconv"
	"testing"

	"github.com/mpyw/zerologlintctx/internal/leanmodel"
)

// leanMemoGraph is a random graph for TestTraceMemoAgreesWithLean: node i is a
// leaf with verdict leaves[i], or, when edges[i] is not nil, a Phi of the
// nodes it names, which may lead back to it. A Phi of none is not nil.
type leanMemoGraph struct {
	leaves []verdict
	edges  [][]int
}

func (g leanMemoGraph) name(i int) string { return "n" + strconv.Itoa(i) }

// isLeaf reports whether node i is a leaf.
func (g leanMemoGraph) isLeaf(i int) bool { return g.edges[i] == nil }

// request is the graph as proof/Main.lean takes it.
func (g leanMemoGraph) request() map[string]any {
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
func (g leanMemoGraph) memoGraph() *memoGraph {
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
func (g leanMemoGraph) reaches() [][]bool {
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

// randomLeanMemoGraph returns a graph of up to ten nodes, made of leaves and
// Phis that point anywhere, as the edges of a loop do.
func randomLeanMemoGraph(rng *rand.Rand) leanMemoGraph {
	n := 1 + rng.IntN(10)
	g := leanMemoGraph{leaves: make([]verdict, n), edges: make([][]int, n)}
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
	graphs := make([]leanMemoGraph, graphCount)
	requests := make([]map[string]any, graphCount)
	for i := range graphs {
		graphs[i] = randomLeanMemoGraph(rng)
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
