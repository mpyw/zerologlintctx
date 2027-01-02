//go:build leanmodel && oracle

// The test here holds the runs of the Lean model to runs of zerolog. The
// theorems say what every run of Prog.step gives, so they say something of a
// Go program only when its runs are among those.
//
//declscope:namespace oracle

package zerologlintctx_test

import (
	"encoding/json"
	"fmt"
	"testing"

	"github.com/mpyw/zerologlintctx/internal/leanmodel"
)

// oracleRunsPerCondition is how many inputs of a program (rec.Inputs) give its
// conditions the same values: one for each loop count, which changes nothing in
// a program with no loop.
const oracleRunsPerCondition = 3

// TestModelRunsAgreeWithZerolog runs the programs of
// TestCtxInPlaceAgreesWithLean on zerolog and as the Lean model does, and
// requires each terminator to log the context, or an event without it, on as
// many runs of one as of the other, for each value of the conditions. The run of the model takes the steps of
// Prog.step and Prog.gstep (Prog.runAs in proof/Main.lean), with each branch
// taken as the conditions say, so it is one that inPlace_sound and
// deferred_sound speak of. They ask for a program with no loop
// (Prog.wfPlace), and so does this test.
func TestModelRunsAgreeWithZerolog(t *testing.T) {
	setExportCatalog(t)
	shape := oracleShape{
		programs: 400,
		source:   func(i int, pkg string) string { return inPlaceProgram(pkg).Example(i) },
	}
	dir := t.TempDir()
	oracleWriteModule(t, dir, shape)
	sites := oracleRun(t, dir)

	sources := make([]string, oraclePrograms(t, shape))
	for i := range sources {
		sources[i] = shape.source(i, fmt.Sprintf("p%04d", i))
	}
	results := runPrograms(t, sources)
	requests := make([]map[string]any, len(results))
	for i, res := range results {
		if res.err != nil {
			t.Fatalf("the exporter refused a program: %v\n%s", res.err, numberedProgram(res.source))
		}
		deferred := []int{}
		for k, d := range res.ir.TermDeferred {
			if d {
				deferred = append(deferred, res.ir.TermCalls[k])
			}
		}
		requests[i] = map[string]any{
			"fn": "runs", "ops": res.ir.Ops, "blocks": res.ir.Blocks, "terms": res.ir.TermCalls, "deferred": deferred,
		}
	}

	counts := map[string]int{}
	for i, answer := range leanmodel.Ask(t, requests) {
		// For each terminator and value of the conditions, with the context
		// and without
		var runs [][8][2]int
		if err := json.Unmarshal(answer, &runs); err != nil {
			t.Fatal(err)
		}
		if runs == nil {
			counts["programs with a loop"]++
			continue
		}
		counts["programs"]++
		ir := results[i].ir
		for k, run := range runs {
			got := sites[fmt.Sprintf("p%04d:%d", i, ir.TermLines[k])]
			var with, without [8]int
			for c, n := range run {
				with[c], without[c] = n[0]*oracleRunsPerCondition, n[1]*oracleRunsPerCondition
			}
			if got.WithBy != with || got.WithoutBy != without || got.Panic != 0 {
				t.Errorf("program %d, line %d: for each value of the conditions, zerolog logs with the context %v times and without it %v times, and %d times in a panic, and the Lean model %v and %v\n%s",
					i, ir.TermLines[k], got.WithBy, got.WithoutBy, got.Panic, with, without, numberedProgram(results[i].source))
			}
			oracleCountRuns(counts, run, ir.TermDeferred[k])
		}
	}
	t.Logf("counts: %v", counts)
	// Each floor is about three quarters of what the programs have.
	for name, floor := range map[string]int{
		"programs": 218, "terminators": 650, "logged": 503, "deferred": 190, "with and without": 35, "with only": 284, "without only": 184, "not on every run": 262,
	} {
		if counts[name] < floor {
			t.Errorf("%s: %d, below its floor of %d", name, counts[name], floor)
		}
	}
}

// oracleCountRuns counts a terminator by what it logs, with the context and
// without it, for each value of the conditions.
func oracleCountRuns(counts map[string]int, byConds [8][2]int, deferred bool) {
	var run [2]int
	for _, n := range byConds {
		run[0] += n[0]
		run[1] += n[1]
	}
	counts["terminators"]++
	if deferred {
		counts["deferred"]++
	}
	switch {
	case run[0] > 0 && run[1] > 0:
		counts["with and without"]++
	case run[0] > 0:
		counts["with only"]++
	case run[1] > 0:
		counts["without only"]++
	}
	if run[0]+run[1] > 0 {
		counts["logged"]++
	}
	// A nil event, or a run that does not get to the terminator
	if run[0]+run[1] < 8 {
		counts["not on every run"]++
	}
}
