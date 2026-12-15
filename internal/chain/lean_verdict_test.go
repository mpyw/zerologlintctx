//go:build leanmodel

// The tests here hold verdict.go's merges to the Lean model in proof/.
// verdict.go is in the core, and some is private to it, so the file joins the
// core, where verdict_test.go sits by its name.
//
//declscope:core

package chain

import (
	"encoding/json"
	"math/rand/v2"
	"slices"
	"testing"

	"github.com/mpyw/zerologlintctx/internal/leanmodel"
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
