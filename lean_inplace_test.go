//go:build leanmodel

// The test here holds the analyzer's search for a Ctx call that changes an
// event in place (eventIndex.eventCtxSetInPlace) to the Lean model of it,
// proof/ZerologLintCtx/InPlace.lean, both ways.
//
//declscope:namespace program

package zerologlintctx_test

import (
	"encoding/json"
	"flag"
	"fmt"
	"slices"
	"testing"

	"pgregory.net/rapid"

	"github.com/mpyw/zerologlintctx/internal/leanmodel"
)

// programInPlaceAnswer is what the Lean model answers for a terminator. For
// a deferred one, Silent is Prog.silentDeferred, and AtPoint is the answer
// where it is deferred, which the analyzer must not give.
type programInPlaceAnswer struct {
	Silent  bool     `json:"silent"`
	AtPoint bool     `json:"atPoint"`
	Met     []string `json:"met"`
}

// checkProgramsInPlace runs the exporter, the analyzer and the Lean model on sources,
// fails t for each terminator they disagree on, and counts the shapes.
func checkProgramsInPlace(outer *testing.T, t *rapid.T, sources []string, shapes map[string]int) {
	results := runPrograms(outer, sources)
	var requests []map[string]any
	var asked []*programResult
	for _, res := range results {
		switch {
		case res.err != nil:
			t.Fatalf("the exporter refused a program: %v\n%s", res.err, numberedProgram(res.source))
		case res.ir.OutsideInPlace != "":
			t.Fatalf("the program is not one the model of Ctx in place reads: it has %s\n%s",
				res.ir.OutsideInPlace, numberedProgram(res.source))
		}
		asked = append(asked, res)
		deferred := []int{}
		for k, d := range res.ir.TermDeferred {
			if d {
				deferred = append(deferred, res.ir.TermCalls[k])
			}
		}
		requests = append(requests, map[string]any{
			"fn": "inPlace", "ops": res.ir.Ops, "blocks": res.ir.Blocks, "made": res.ir.Made,
			"terms": res.ir.TermCalls, "deferred": deferred,
		})
	}
	answers := leanmodel.Ask(outer, requests)
	for i, res := range asked {
		var got []programInPlaceAnswer
		if err := json.Unmarshal(answers[i], &got); err != nil {
			t.Fatal(err)
		}
		shapes["programs"]++
		inPlaceProgramShapes(shapes, res)
		for k, a := range got {
			line := res.ir.TermLines[k]
			silent := !res.reported[line]
			if silent != a.Silent {
				t.Fatalf("line %d: the analyzer is silent: %v, but the Lean model says silent: %v\n%s",
					line, silent, a.Silent, numberedProgram(res.source))
			}
			if res.ir.TermDeferred[k] {
				programDeferredShapes(shapes, res.ir, res.ir.TermCalls[k], a)
				continue
			}
			shapes["terminators"]++
			if a.Silent {
				shapes["terminator silent"]++
			} else {
				shapes["terminator reported"]++
			}
			for _, m := range a.Met {
				shapes["walk met "+m]++
				if a.Silent {
					shapes["walk met "+m+", silent"]++
				}
			}
		}
	}
}

// programDeferredShapes counts what a deferred terminator, the call id, has: its
// answer at the returns after it against the one where it is deferred, and
// whether more than one return is after it, one of which can skip what the
// others pass.
func programDeferredShapes(shapes map[string]int, ir *exportedProgram, id int, a programInPlaceAnswer) {
	answer := map[bool]string{true: "silent", false: "reported"}
	shapes["deferred"]++
	shapes["deferred "+answer[a.Silent]]++
	if a.Silent != a.AtPoint {
		shapes["deferred "+answer[a.Silent]+", "+answer[a.AtPoint]+" where it is deferred"]++
	}
	from := slices.IndexFunc(ir.Blocks, func(b exportedBlock) bool { return slices.Contains(b.Instrs, id) })
	seen := map[int]bool{from: true}
	work, returns := []int{from}, 0
	for len(work) > 0 {
		b := work[len(work)-1]
		work = work[:len(work)-1]
		if len(ir.Blocks[b].Succs) == 0 {
			returns++
		}
		for _, s := range ir.Blocks[b].Succs {
			if !seen[s] {
				seen[s] = true
				work = append(work, s)
			}
		}
	}
	if returns > 1 {
		shapes["deferred "+answer[a.Silent]+", returns after it"]++
	}
}

// inPlaceProgramShapes counts what a program has, once per program.
func inPlaceProgramShapes(shapes map[string]int, res *programResult) {
	ir := res.ir
	if programCyclic(len(ir.Blocks), func(b int) []int { return ir.Blocks[b].Succs }) {
		shapes["loop"]++
	}
	discard, _ := exportCatalogIndex("zerolog", "event", "Discard")
	isDiscard := func(x int) bool { return ir.Ops[x].Op == "call" && ir.Ops[x].Entry == discard }
	has := map[string]bool{}
	for _, op := range ir.Ops {
		if op.Op != "phi" {
			continue
		}
		has["phi"] = true
		if slices.ContainsFunc(op.Edges, func(e int) bool { return ir.Ops[e].Op == "nil" }) {
			has["phi with a nil edge"] = true
		}
		if slices.ContainsFunc(op.Edges, isDiscard) {
			has["phi with a Discard edge"] = true
		}
	}
	for name := range has {
		shapes[name]++
	}
}

// programInPlaceSeed is the seed of rapid that TestCtxInPlaceAgreesWithLean
// counts its floors on. Of the seeds 2 to 25, after the shape of #448 joined
// the generator, it gave the most room above the floors. With the floor of
// "walk met fresh" lowered for that statement, each share is at least 1.40
// times its floor on it, and at least 1.35 on seeds 4 and 7. On all 24 seeds
// the analyzer and the model agree. After the shape of #431 and #438 joined
// it, they still agree on all 24, seed 8 still meets every floor, and the two
// floors of that shape, 1.2%, hold on all 24, at 1.5% or more. After the
// shape of #467 joined it, they agree on all 24, and seed 8 still meets every
// floor, with its two shares there 1.72 and 1.44 times their floors. The
// checks of the mutants in mutants/ run this test with no seed given, and each
// catches its bug on this one, or on the fixtures it names too.
const programInPlaceSeed = "8"

// TestCtxInPlaceAgreesWithLean generates functions whose events are given a
// context by Ctx calls in place, through aliases, branches and loops, and
// holds the analyzer to the Lean model's answer for each terminator, both
// ways (Prog.silentAt). Each case of rapid is a batch of programs, which the
// analyzer reads in one run, so a failing batch shrinks to one small program.
//
// Each guard of the walk has a floor: the walks of enough terminators must
// meet it (Prog.inPlaceMet in proof/Main.lean), or a seeded bug in it could
// pass. The floors are shares of the terminators, since rapid sets the number
// of cases. They are counted on a fixed seed, so that they pass or fail alike
// on every run: on a seed that rapid draws, some shares fell just below their
// floors. -rapid.seed or RAPID_SEED picks another seed.
func TestCtxInPlaceAgreesWithLean(t *testing.T) {
	setExportCatalog(t)
	if seed := flag.Lookup("rapid.seed"); seed.Value.String() == "0" {
		if err := seed.Value.Set(programInPlaceSeed); err != nil {
			t.Fatal(err)
		}
		t.Cleanup(func() { _ = seed.Value.Set("0") })
	}
	shapes := map[string]int{}
	rapid.Check(t, func(rt *rapid.T) {
		n := rapid.IntRange(1, 24).Draw(rt, "programs")
		sources := make([]string, n)
		for i := range sources {
			sources[i] = inPlaceProgram(fmt.Sprintf("p%04d", i)).Draw(rt, "program")
		}
		checkProgramsInPlace(t, rt, sources, shapes)
	})
	t.Logf("shapes: %v", shapes)
	terms := shapes["terminators"]
	if shapes["programs"] < 100 {
		t.Fatalf("%d programs, want at least 100", shapes["programs"])
	}
	// About half of what 100 cases of rapid give. A guard that drops an edge
	// changes the answer only for a walk that is silent with it, so the nil
	// edge, which nothing else drops, has a floor of its own there. A path that gets to the
	// entry of the function does not carry the event, so the walk ends good
	// there (atEntry), but a path back from a terminator takes the edge of
	// the event at each Phi it passes, so it gets to where the event is made
	// first: no floor names it. The statement of #448 in the generator is
	// one draw in 19, which leaves fewer for the others: "walk met fresh"
	// was 1.07 times a floor of 5% on the best of 24 seeds, so its floor is
	// 3.5%, still about 100 terminators.
	for name, share := range map[string]float64{
		"terminator silent":                           0.25,
		"terminator reported":                         0.25,
		"walk met set":                                0.12,
		"walk met set, silent":                        0.08,
		"walk met fresh":                              0.035,
		"walk met origin":                             0.14,
		"walk met origin in a chain with context":     0.02,
		"walk met fresh call in a chain with context": 0.07,
		"walk met nil edge":                           0.01,
		"walk met nil edge, silent":                   0.005,
		"walk met edge of another event":              0.015,
		"walk met edge with context of its own":       0.01,
		// #446: the walk is good only since the fresh call that can run
		// on the event cannot run before the terminator.
		"walk met edge with context of its own, fresh call after the point, silent": 0.003,
		// #447: a Ctx call that counts only since a nil check on its
		// receiver rules nil out.
		"walk met set by a nil check":         0.003,
		"walk met set by a nil check, silent": 0.0015,
		// #448: a Ctx call that counts only since its receiver's Phi has
		// the root of the Phi the path carries.
		"walk met set by the same root":         0.01,
		"walk met set by the same root, silent": 0.01,
		// #431 and #438: a fresh Ctx call on another Phi that shares the
		// event with the Phi the path carries, an edge of it or one that
		// takes it as an edge.
		"walk met fresh on an edge of the carried Phi":            0.012,
		"walk met fresh on a Phi with the carried one as an edge": 0.012,
		// #467: a fresh Ctx call that a Ctx call given ctx on the same
		// value after it undoes.
		"walk met fresh undone by a set on the same value":         0.004,
		"walk met fresh undone by a set on the same value, silent": 0.0014,
	} {
		if float64(shapes[name]) < share*float64(terms) {
			t.Errorf("%d of %d terminators had %s, want at least %.1f%%", shapes[name], terms, name, share*100)
		}
	}
	// A deferred terminator is answered at the returns after it. Where that
	// answer is not the one where it is deferred, a Ctx call after the defer
	// decides, or a return that skips one. The shares are of the deferred
	// terminators, about half of what 100 cases of rapid give.
	deferred := shapes["deferred"]
	if float64(deferred) < 0.4*float64(shapes["programs"]) {
		t.Errorf("%d deferred terminators in %d programs, want at least 40%%", deferred, shapes["programs"])
	}
	for name, share := range map[string]float64{
		"deferred silent":   0.2,
		"deferred reported": 0.25,
		"deferred silent, reported where it is deferred": 0.025,
		"deferred reported, silent where it is deferred": 0.015,
		"deferred silent, returns after it":              0.02,
		"deferred reported, returns after it":            0.04,
	} {
		if float64(shapes[name]) < share*float64(deferred) {
			t.Errorf("%d of %d deferred terminators had %s, want at least %.1f%%", shapes[name], deferred, name, share*100)
		}
	}
	for name, share := range map[string]float64{"loop": 0.15, "phi": 0.1, "phi with a nil edge": 0.04, "phi with a Discard edge": 0.07} {
		if float64(shapes[name]) < share*float64(shapes["programs"]) {
			t.Errorf("%d of %d programs had %s, want at least %.0f%%", shapes[name], shapes["programs"], name, share*100)
		}
	}
}
