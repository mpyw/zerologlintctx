//go:build leanmodel

// The tests here hold the analyzer to the Lean model in proof/ on generated
// programs. They live in an external test package, so no private code of the
// analyzer is in reach. lean_memory_shapes_test.go and
// lean_closure_shapes_test.go count the shapes of each program for its floors,
// and join this file's namespace.
//
//declscope:namespace program

package zerologlintctx_test

import (
	"encoding/json"
	"fmt"
	"math/rand/v2"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"golang.org/x/tools/go/analysis/analysistest"

	"github.com/mpyw/zerologlintctx"
	"github.com/mpyw/zerologlintctx/internal/leanmodel"
)

// programRecorder keeps what analysistest says went wrong, instead of failing
// the test: a program that the analyzer is silent on, and that has no want
// comment, is expected here.
type programRecorder struct{ messages []string }

func (r *programRecorder) Errorf(format string, args ...any) {
	r.messages = append(r.messages, fmt.Sprintf(format, args...))
}

// problems are the messages that are not a finding of the analyzer, which
// has no want comment here to match.
func (r *programRecorder) problems() []string {
	var out []string
	for _, m := range r.messages {
		if !strings.Contains(m, "unexpected diagnostic") {
			out = append(out, m)
		}
	}
	return out
}

// writeProgramPackages writes each source as a package of its own, under a
// GOPATH tree that has the zerolog stubs of testdata, and returns the tree and
// the names of the packages.
func writeProgramPackages(t *testing.T, sources []string) (string, []string) {
	t.Helper()
	dir := t.TempDir()
	if err := os.CopyFS(filepath.Join(dir, "src"), os.DirFS(filepath.Join(analysistest.TestData(), "src"))); err != nil {
		t.Fatal(err)
	}
	names := make([]string, len(sources))
	for i, src := range sources {
		names[i] = fmt.Sprintf("p%04d", i)
		pkgDir := filepath.Join(dir, "src", names[i])
		if err := os.MkdirAll(pkgDir, 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(pkgDir, "a.go"), []byte(src), 0o600); err != nil {
			t.Fatal(err)
		}
	}
	return dir, names
}

// programResult is what one generated program came to.
type programResult struct {
	source   string
	ir       *exportedProgram
	err      error
	reported map[int]bool // the lines the analyzer reports
	verdicts []string     // of the terminators, by the Lean model
}

// runPrograms runs the exporter and the analyzer on each source.
func runPrograms(t *testing.T, sources []string) []*programResult {
	t.Helper()
	dir, names := writeProgramPackages(t, sources)
	results := make([]*programResult, len(sources))
	index := make(map[string]int, len(names))
	for i, name := range names {
		results[i] = &programResult{source: sources[i], reported: map[int]bool{}}
		index[name] = i
	}

	rec := &programRecorder{}
	for _, r := range analysistest.Run(rec, dir, exportAnalyzer, names...) {
		res := results[index[r.Action.Package.PkgPath]]
		if r.Err != nil {
			res.err = r.Err
			continue
		}
		res.ir, _ = r.Result.(*exportedProgram)
	}
	if p := rec.problems(); len(p) > 0 {
		t.Fatalf("the exporter did not run: %s", strings.Join(p, "\n"))
	}

	rec = &programRecorder{}
	for _, r := range analysistest.Run(rec, dir, zerologlintctx.Analyzer, names...) {
		res := results[index[r.Action.Package.PkgPath]]
		if r.Err != nil {
			t.Fatalf("the analyzer failed on %s: %v\n%s", r.Action.Package.PkgPath, r.Err, res.source)
		}
		for _, d := range r.Diagnostics {
			res.reported[r.Pass.Fset.Position(d.Pos).Line] = true
		}
	}
	if p := rec.problems(); len(p) > 0 {
		t.Fatalf("the analyzer did not run: %s", strings.Join(p, "\n"))
	}
	return results
}

// askPrograms puts the terminators of each program to the Lean model.
func askPrograms(t *testing.T, results []*programResult) {
	t.Helper()
	var requests []map[string]any
	var asked []*programResult
	for _, res := range results {
		if res.ir == nil {
			continue
		}
		asked = append(asked, res)
		requests = append(requests, map[string]any{
			"fn": "program", "ops": res.ir.Ops, "blocks": res.ir.Blocks, "made": res.ir.Made,
			"escapes": res.ir.Escapes, "terms": res.ir.Terms,
		})
	}
	answers := leanmodel.Ask(t, requests)
	for i, res := range asked {
		if err := json.Unmarshal(answers[i], &res.verdicts); err != nil {
			t.Fatal(err)
		}
	}
}

// TestProgramAgreesWithLean generates programs with branches, loops, nil
// events and chains with and without context, reads the SSA of each into the
// Lean model's program, and holds the analyzer to what the model's trace says
// of each terminator: the analyzer is silent on it exactly when the trace is
// yes.
//
// A program that calls Event.Ctx on its events is held to less. The analyzer
// then also looks for a Ctx call that changes the event in place, which the
// model has not got, and it may find context where the trace of the chain
// finds none, such as for a method called on a nil event, which logs
// nothing. So the trace being yes must still make the analyzer silent, and
// the programs must have terminators that the analyzer is silent on and the
// model is not, or the test no longer reaches that part of the analyzer.
// Where the model of that search reads the program (Prog.silentAt), the
// analyzer is held to it both ways.
func TestProgramAgreesWithLean(t *testing.T) {
	setExportCatalog(t)
	t.Run("without Ctx calls on events", func(t *testing.T) {
		shapes := checkPrograms(t, 600, 7, genOptions{}, false)
		requireProgramFloors(t, shapes, map[string]int{
			"programs": 600, "terminators": 2000,
			"terminator yes": 400, "terminator neutral": 40, "terminator no": 1500,
			"loop": 200, "phi": 250, "phi with a nil edge": 120, "phi with three edges": 120,
			"phi that a loop feeds back": 110, "chain call on a Phi": 140,
			"Output": 170, "fresh context": 130, "context from the context in scope": 270,
			"zerolog.Ctx": 150, "global logger": 55,
		})
	})
	t.Run("through func literals", func(t *testing.T) {
		shapes := checkPrograms(t, 1500, 17, genOptions{literals: true, oneTerminator: true}, false)
		requireProgramFloors(t, shapes, map[string]int{
			"programs": 1500, "terminators": 1500,
			"terminator yes": 300, "terminator neutral": 10, "terminator no": 800,
			"loop": 500, "phi": 500, "func literal called": 1000, "func literal called twice": 600,
			"func literal call that a loop feeds back": 500,
			"func literal called twice and fed back":   450,
		})
	})
	t.Run("through memory", func(t *testing.T) {
		shapes := checkPrograms(t, 800, 23, genOptions{stores: true}, false)
		requireProgramFloors(t, shapes, map[string]int{
			"programs": 800, "terminators": 2300,
			"terminator yes": 600, "terminator neutral": 550, "terminator no": 1000,
			"terminator read from memory":                       450,
			"terminator read from memory, yes":                  400,
			"terminator read from memory, neutral":              550,
			"terminator read from memory, no":                   700,
			"loop":                                              180,
			"phi":                                               100,
			"store to a field":                                  380,
			"store to a slice element":                          290,
			"store to an element at a constant":                 280,
			"store to an element at a parameter":                270,
			"store to an element at a loop counter":             60,
			"store through a pointer parameter":                 190,
			"load through a pointer parameter":                  260,
			"Logger stored in a field":                          130,
			"Logger read from a field":                          280,
			"nil stored":                                        110,
			"variable made in a loop":                           55,
			"read of a slice that no store reaches":             100,
			"read of a variable that no store reaches":          310,
			"read of a pointer parameter that no store reaches": 180,
			"store with cover must of a read":                   470,
			"store with cover may of a read":                    230,
			"store with cover none of a read":                   480,
		})
	})
	t.Run("through closures", func(t *testing.T) {
		shapes := checkPrograms(t, 800, 29, genOptions{closures: true}, false)
		requireProgramFloors(t, shapes, map[string]int{
			"programs": 800, "terminators": 5000,
			"closure called": 800, "closure called twice": 200, "two closures": 250,
			"closure call in a loop": 110, "closure with a branch": 450, "closure with a loop": 250,
			"closure reads a captured variable": 800, "closure reads a captured logger": 500,
			"captured event written after the closure is made":        380,
			"captured event written between two calls":                95,
			"terminator in a closure, yes":                            550,
			"terminator in a closure, neutral":                        320,
			"terminator in a closure, no":                             1800,
			"terminator on a captured event in a closure, yes":        280,
			"terminator on a captured event in a closure, neutral":    270,
			"terminator on a captured event in a closure, no":         690,
			"terminator on an event that a closure captures, yes":     390,
			"terminator on an event that a closure captures, neutral": 350,
			"terminator on an event that a closure captures, no":      870,
		})
	})
	t.Run("through deferred closures", func(t *testing.T) {
		shapes := checkPrograms(t, 800, 31, genOptions{closures: true, deferred: true}, false)
		requireProgramFloors(t, shapes, map[string]int{
			"programs": 800, "terminators": 5400,
			"closure deferred": 440, "closure deferred twice": 125, "closure deferred in a loop": 75,
			"closure called and closure deferred":       140,
			"return on a path that skips a defer":       150,
			"captured event written after a defer":      120,
			"terminator in a deferred closure, yes":     300,
			"terminator in a deferred closure, neutral": 170,
			"terminator in a deferred closure, no":      1050,
		})
	})
	t.Run("through closures that escape", func(t *testing.T) {
		shapes := checkPrograms(t, 800, 37, genOptions{closures: true, deferred: true, escapes: true}, false)
		requireProgramFloors(t, shapes, map[string]int{
			"programs": 800, "terminators": 5400,
			"closure started with go": 140, "closure passed to a call": 140, "closure stored": 165,
			"closure called and deferred":                                 135,
			"captured event written after a closure that escapes is made": 280,
			"terminator in a closure that escapes, yes":                   330,
			"terminator in a closure that escapes, neutral":               205,
			"terminator in a closure that escapes, no":                    1400,
		})
	})
	t.Run("with Ctx calls on events", func(t *testing.T) {
		shapes := checkPrograms(t, 1000, 13, genOptions{ctxCalls: true}, true)
		requireProgramFloors(t, shapes, map[string]int{
			"programs": 1000, "terminators": 2500,
			"terminator yes": 500, "terminator no": 1500,
			"loop": 300, "phi": 300, "phi with a nil edge": 150,
			"Event.Ctx": 350, "Event.Ctx with a fresh context": 200,
			"silent where the trace of the chain is no": 8,
			"terminator held both ways by the walk":     400,
		})
	})
}

// checkPrograms generates programs from seed, and holds the analyzer to the
// Lean model on them: both ways, or, when oneWay, only that the analyzer is
// silent on each terminator that the model's trace says yes of.
func checkPrograms(t *testing.T, programs int, seed uint64, opts genOptions, oneWay bool) map[string]int {
	t.Helper()
	rng := rand.New(rand.NewPCG(seed, 11))
	sources := make([]string, programs)
	for i := range sources {
		sources[i] = genProgram(fmt.Sprintf("p%04d", i), rng, opts)
	}
	results := runPrograms(t, sources)
	askPrograms(t, results)

	shapes := map[string]int{}
	for _, res := range results {
		if res.err != nil {
			t.Errorf("the exporter refused a program: %v\n%s", res.err, res.source)
			continue
		}
		countProgramShapes(shapes, res)
		for i, v := range res.verdicts {
			line := res.ir.TermLines[i]
			silent := !res.reported[line]
			switch {
			case silent == (v == "yes"):
			case oneWay && silent:
				shapes["silent where the trace of the chain is no"]++
			default:
				t.Errorf("line %d: the analyzer is silent: %v, but the Lean model says %s\n%s",
					line, silent, v, numberedProgram(res.source))
			}
		}
	}
	if oneWay {
		checkProgramsWalk(t, results, shapes)
	}
	t.Logf("shapes: %v", shapes)
	return shapes
}

// checkProgramsWalk holds the analyzer to the Lean model of its walk for Ctx
// in place (Prog.silentAt), both ways, on each program that the model reads:
// one with no memory, closure or func literal next to a Ctx call, and no event
// made in a loop.
func checkProgramsWalk(t *testing.T, results []*programResult, shapes map[string]int) {
	t.Helper()
	var requests []map[string]any
	var asked []*programResult
	for _, res := range results {
		if res.ir == nil || res.ir.OutsideInPlace != "" {
			continue
		}
		asked = append(asked, res)
		requests = append(requests, map[string]any{
			"fn": "inPlace", "ops": res.ir.Ops, "blocks": res.ir.Blocks, "made": res.ir.Made,
			"terms": res.ir.TermCalls,
		})
	}
	answers := leanmodel.Ask(t, requests)
	for i, res := range asked {
		var got []programInPlaceAnswer
		if err := json.Unmarshal(answers[i], &got); err != nil {
			t.Fatal(err)
		}
		for k, a := range got {
			line := res.ir.TermLines[k]
			if silent := !res.reported[line]; silent != a.Silent {
				t.Errorf("line %d: the analyzer is silent: %v, but the Lean model of Ctx in place says silent: %v\n%s",
					line, silent, a.Silent, numberedProgram(res.source))
			}
			shapes["terminator held both ways by the walk"]++
		}
	}
}

// requireProgramFloors fails for each shape that fewer programs had than its
// floor: a shape that is never generated is not tested.
func requireProgramFloors(t *testing.T, shapes, floors map[string]int) {
	t.Helper()
	for name, min := range floors {
		if shapes[name] < min {
			t.Errorf("%d programs had %s, want at least %d", shapes[name], name, min)
		}
	}
}

// numberedProgram prefixes each line of src with its number.
func numberedProgram(src string) string {
	lines := strings.Split(src, "\n")
	for i := range lines {
		lines[i] = fmt.Sprintf("%3d  %s", i+1, lines[i])
	}
	return strings.Join(lines, "\n")
}

// countProgramShapes counts, for a floor, what a program has of each shape,
// once per program for those of the program, and once per terminator for those.
func countProgramShapes(shapes map[string]int, res *programResult) {
	shapes["programs"]++
	ir := res.ir
	for _, v := range res.verdicts {
		shapes["terminators"]++
		shapes["terminator "+map[string]string{"yes": "yes", "neutral": "neutral", "no": "no"}[v]]++
	}
	programMemoryShapes(shapes, res)
	programClosureShapes(shapes, res)
	has := map[string]bool{}
	for _, op := range ir.Ops {
		switch op.Op {
		case "phi":
			has["phi"] = true
			if len(op.Edges) >= 3 {
				has["phi with three edges"] = true
			}
			for _, e := range op.Edges {
				if ir.Ops[e].Op == "nil" {
					has["phi with a nil edge"] = true
				}
			}
		case "call":
			if op.Recv != nil && ir.Ops[*op.Recv].Op == "phi" {
				has["chain call on a Phi"] = true
			}
		case "litParam":
			has["func literal called"] = true
			if len(op.Edges) >= 2 {
				has["func literal called twice"] = true
			}
		}
	}
	if programCyclic(len(ir.Blocks), func(b int) []int { return ir.Blocks[b].Succs }) {
		has["loop"] = true
	}
	deps := func(x int) []int {
		switch op := ir.Ops[x]; op.Op {
		case "phi", "litParam":
			return op.Edges
		case "litCall":
			return []int{op.Param, op.Arg}
		default:
			if op.Recv != nil {
				return []int{*op.Recv}
			}
			return nil
		}
	}
	if programCyclic(len(ir.Ops), deps) {
		has["phi that a loop feeds back"] = true
	}
	for x, op := range ir.Ops {
		if op.Op != "litCall" || !programReaches(x, x, deps) {
			continue
		}
		has["func literal call that a loop feeds back"] = true
		if len(ir.Ops[op.Param].Edges) >= 2 {
			has["func literal called twice and fed back"] = true
		}
	}
	for name := range has {
		shapes[name]++
	}
	src := res.source
	for name, needle := range map[string]string{
		"Output": ".Output(w)", "fresh context": "context.Background()", "context from the context in scope": "Ctx(ctx)",
		"zerolog.Ctx": "zerolog.Ctx(ctx).Info()", "global logger": "log.Info()",
		"Event.Ctx": ".Ctx(ctx)\n", "Event.Ctx with a fresh context": "Ctx(context.Background())\n",
	} {
		if strings.Contains(src, needle) {
			shapes[name]++
		}
	}
}

// programReaches reports whether to can be got to from from, by one step or
// more.
func programReaches(from, to int, next func(int) []int) bool {
	seen := map[int]bool{}
	var visit func(int) bool
	visit = func(x int) bool {
		for _, y := range next(x) {
			if y == to {
				return true
			}
			if !seen[y] {
				seen[y] = true
				if visit(y) {
					return true
				}
			}
		}
		return false
	}
	return visit(from)
}

// programCyclic reports whether the graph of n nodes has a cycle.
func programCyclic(n int, next func(int) []int) bool {
	const visiting, done = 1, 2
	state := make([]int, n)
	var visit func(int) bool
	visit = func(x int) bool {
		state[x] = visiting
		for _, y := range next(x) {
			if state[y] == visiting || (state[y] == 0 && visit(y)) {
				return true
			}
		}
		state[x] = done
		return false
	}
	for x := range n {
		if state[x] == 0 && visit(x) {
			return true
		}
	}
	return false
}

// programOrCycleHeaderFirst and programOrCycleAfterLoop are one event, which
// has context on every path, and which a func literal that returns it is called
// on twice: once for another event that has none. The trace answers differently
// for the terminator in the loop and for the one after it. See #408.
const (
	programOrCycleHeaderFirst = `package orcycle

import (
	"context"
	"io"

	"github.com/rs/zerolog"
	"github.com/rs/zerolog/log"
)

var _ = log.Info

func f(ctx context.Context, w io.Writer, c0, c1, c2 bool, n int) {
	l0 := zerolog.New(w)
	id := func(e *zerolog.Event) *zerolog.Event { return e }
	_ = id(l0.Info())
	l1 := l0.With().Ctx(ctx).Logger()
	e := l1.Info()
	for range n {
		e.Msg("m")
		e = id(e)
	}
}
`
	programOrCycleAfterLoop = `package orcycle

import (
	"context"
	"io"

	"github.com/rs/zerolog"
	"github.com/rs/zerolog/log"
)

var _ = log.Info

func f(ctx context.Context, w io.Writer, c0, c1, c2 bool, n int) {
	l0 := zerolog.New(w)
	id := func(e *zerolog.Event) *zerolog.Event { return e }
	_ = id(l0.Info())
	l1 := l0.With().Ctx(ctx).Logger()
	e := l1.Info()
	for range n {
		e = id(e)
	}
	e.Msg("m")
}
`
)

// programOrderBoth and programOrderLoopOnly are the same loop with one
// terminator in it. The analyzer is silent on it alone, as the model says. With
// another terminator after the loop, which it traces first, it reports it: what
// it kept of the loop's Phi when it traced the other one is a `no`, from the
// entry it had there (#408).
const (
	programOrderBoth = `package order

import (
	"context"
	"io"

	"github.com/rs/zerolog"
)

func f(ctx context.Context, w io.Writer, c0, c1, c2 bool, n int) {
	id := func(e *zerolog.Event) *zerolog.Event { return e }
	var e *zerolog.Event
	if c1 {
		e = zerolog.Ctx(ctx).Info()
		for c0 {
			e = id(e)
			e.Msg("m") // loop
		}
		e = id(e)
	} else {
		e = id(e)
	}
	e.Msg("m") // after
}
`
	programOrderLoopOnly = `package order

import (
	"context"
	"io"

	"github.com/rs/zerolog"
)

func f(ctx context.Context, w io.Writer, c0, c1, c2 bool, n int) {
	id := func(e *zerolog.Event) *zerolog.Event { return e }
	var e *zerolog.Event
	if c1 {
		e = zerolog.Ctx(ctx).Info()
		for c0 {
			e = id(e)
			e.Msg("m") // loop
		}
		e = id(e)
	} else {
		e = id(e)
	}
	_ = e
}
`
)

// programLineOf is the line of src that has marker.
func programLineOf(t *testing.T, src, marker string) int {
	t.Helper()
	for i, l := range strings.Split(src, "\n") {
		if strings.HasSuffix(l, marker) {
			return i + 1
		}
	}
	t.Fatalf("no line ends with %q", marker)
	return 0
}

// TestTraceOrderMattersToAnalyzer is the second way that a cycle through `or`
// shows (#408): the answer for a terminator depends on which terminator the
// analyzer traced before it, since it keeps what it found of a Phi that a
// cycle was open on. The model answers for each terminator alone. It must
// still differ from the analyzer here, or the gap is fixed and this row is
// stale.
func TestTraceOrderMattersToAnalyzer(t *testing.T) {
	setExportCatalog(t)
	results := runPrograms(t, []string{programOrderBoth, programOrderLoopOnly})
	askPrograms(t, results)
	for _, res := range results {
		if res.err != nil {
			t.Fatalf("the exporter refused a program: %v\n%s", res.err, res.source)
		}
	}
	verdictAt := func(res *programResult, line int) string {
		for i, l := range res.ir.TermLines {
			if l == line {
				return res.verdicts[i]
			}
		}
		t.Fatalf("no terminator at line %d", line)
		return ""
	}
	both, only := results[0], results[1]
	loopBoth, loopOnly := programLineOf(t, programOrderBoth, "// loop"), programLineOf(t, programOrderLoopOnly, "// loop")
	if got := verdictAt(both, loopBoth); got != "yes" {
		t.Errorf("the model says %s for the loop terminator, want yes", got)
	}
	if got := verdictAt(only, loopOnly); got != "yes" {
		t.Errorf("the model says %s for the loop terminator alone, want yes", got)
	}
	if only.reported[loopOnly] {
		t.Errorf("the analyzer reports the loop terminator alone, which the model says is yes\n%s", numberedProgram(only.source))
	}
	if !both.reported[loopBoth] {
		t.Errorf("the analyzer is silent on the loop terminator that it traces second: the gap of #408 is gone, so delete this test and its row\n%s", numberedProgram(both.source))
	}
}

// TestOrCycleAgreesWithLean holds the analyzer to the Lean model on the
// shape of #408, which the model has: the trace of an event that a func
// literal is called on in a loop answers `no` for the terminator at the top
// of the loop, and `yes` for the one after it, though both events have
// context on every path (Adequate.silent_sound is why the `yes` is true, and
// Cycle.alt_cycle_entry_matters is the same graph in miniature).
func TestOrCycleAgreesWithLean(t *testing.T) {
	setExportCatalog(t)
	results := runPrograms(t, []string{programOrCycleHeaderFirst, programOrCycleAfterLoop})
	askPrograms(t, results)
	for i, want := range []struct {
		verdict  string
		reported bool
	}{{"no", true}, {"yes", false}} {
		res := results[i]
		if res.err != nil {
			t.Fatalf("the exporter refused a program: %v\n%s", res.err, res.source)
		}
		if len(res.verdicts) != 1 || res.verdicts[0] != want.verdict {
			t.Errorf("the Lean model says %v, want %s\n%s", res.verdicts, want.verdict, numberedProgram(res.source))
		}
		if got := res.reported[res.ir.TermLines[0]]; got != want.reported {
			t.Errorf("the analyzer reports the terminator: %v, want %v\n%s", got, want.reported, numberedProgram(res.source))
		}
	}
}
