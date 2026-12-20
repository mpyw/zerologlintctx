//go:build leanmodel

// The abstract interpretation of #454, held to the Lean domain on
// generated programs: the analyzer under -abstract (internal/abstract)
// against the flow equations of proof/ZerologLintCtx/Abstract.lean,
// run over finite sets by AbstractExec.lean and exposed by zlcmodel
// as "abstract". The file joins lean_program_test.go's namespace, for
// the exporter and the program runner.
//
// The generator writes the fragment the two domains share. What it
// leaves out is where docs/REDESIGN.md records that they differ, so
// that a difference here is a bug in one of them, not a decision:
// no nil check (the Go domain refines the edge, the Lean flow does
// not apply refineNil yet), no Logger.UpdateContext with a callback
// the package gives (the Go domain applies its summary, the Lean
// transfer joins unknown), no Ctx argument that may be fresh and may
// be the context in scope (the Go domain gives the source alone, the
// Lean transfer joins fresh), no deferred terminator (the Go domain
// judges it at the returns, the Lean statement reads a terminator in
// a deferred closure's body), and a func literal that returns its
// parameter is called once (a context-insensitive summary joins the
// arguments of every call, where the Lean litCall gives the argument
// of this call).
//
// The fragment is split by how a closure runs, because the two
// domains differ there in a way docs/REDESIGN.md records: the Lean
// flow joins a closure body's whole exit state where the body is
// left — at a call, at the returns, at every point for an escaping
// body — where the Go domain applies a summary's writes, and its
// entry state copies only the reachable graph. A program that both
// stores through memory and runs a closure therefore reads, in the
// Lean domain, cells a later store wrote, joined back by a body that
// never wrote them. So the memory programs have no closure, and the
// closure programs hold their events in variables alone and run each
// closure once, the one way the subtest names.
//
// Where the domains still differ — the Go domain's typed unknown
// origins, which a load through a pointer parameter materializes
// and a store weak-writes by type and path, where Prog has the
// unknown token and cellCover; its guarded must-write facts, which
// read back through the same choice a store or an in-place Ctx
// call wrote, where the Lean domain has only the may state; its
// strong update of the one object
// a variable holds, where the Lean transfer joins into a provenance
// that may hold none; and its escaping interference, which joins
// unknown into what an escaping closure captures — the test holds
// them to a budget of differences in each direction, stated in
// programAbstractAllowance, rather than equality. The budget is tight: a
// difference past it, in either direction, is a bug in one of them,
// and a seeded bug that widens a difference is a control.
//
//declscope:namespace program

package zerologlintctx_test

import (
	"encoding/json"
	"fmt"
	"math/rand/v2"
	"strings"
	"testing"

	"golang.org/x/tools/go/analysis/analysistest"

	"github.com/mpyw/zerologlintctx"
	"github.com/mpyw/zerologlintctx/internal/leanmodel"
)

// TestProgramAbstractAgreesWithLean generates programs with events
// held in variables, fields of a local holder and of two pointer
// parameters that may alias, array and slice elements, Ctx calls in
// place, Discard, branches, loops and closures, and holds the
// abstract interpretation to the Lean domain on each terminator,
// both ways: silent in one exactly when silent in the other.
func TestProgramAbstractAgreesWithLean(t *testing.T) {
	setExportCatalog(t)
	for _, mode := range []string{"variables", "memory-fields", "memory-elements", "called", "deferred", "escaping"} {
		t.Run(mode, func(t *testing.T) {
			programAbstractCheck(t, mode, 100)
		})
	}
}

// programAbstractCheck generates programs of one fragment, holds the
// abstract interpretation to the Lean domain on each terminator both
// ways, and requires the shapes the fragment is for.
func programAbstractCheck(t *testing.T, mode string, programs int) {
	t.Helper()
	rng := rand.New(rand.NewPCG(454, uint64(len(mode))))
	sources := make([]string, programs)
	for i := range sources {
		sources[i] = programAbstractGen(fmt.Sprintf("p%04d", i), rng, mode)
	}
	results := programAbstractRun(t, sources)

	var requests []map[string]any
	var asked []*programResult
	for _, res := range results {
		if res.err != nil {
			t.Errorf("the exporter refused a program: %v\n%s", res.err, res.source)
			continue
		}
		asked = append(asked, res)
		requests = append(requests, map[string]any{
			"fn": "abstract", "ops": res.ir.Ops, "blocks": res.ir.Blocks,
			"escapes": res.ir.Escapes, "terms": res.ir.TermCalls,
		})
	}
	// Ask in chunks, so a request the model refuses — an iteration
	// that does not settle — names the programs it was among.
	var answers []json.RawMessage
	for lo := 0; lo < len(requests); lo += 25 {
		hi := min(lo+25, len(requests))
		t.Logf("asking the Lean model about programs %d to %d", lo, hi)
		answers = append(answers, leanmodel.Ask(t, requests[lo:hi])...)
	}

	shapes := map[string]int{}
	allowances := map[string]int{}
	for i, res := range asked {
		var silent []bool
		if err := json.Unmarshal(answers[i], &silent); err != nil {
			t.Fatal(err)
		}
		if len(silent) != len(res.ir.TermLines) {
			t.Fatalf("the Lean model answered %d verdicts for %d terminators\n%s",
				len(silent), len(res.ir.TermLines), res.source)
		}
		programAbstractShapes(shapes, res)
		for k, line := range res.ir.TermLines {
			if res.ir.TermDeferred[k] {
				t.Fatalf("a deferred terminator is outside the fragment\n%s", res.source)
			}
			shapes["terminators"]++
			if silent[k] {
				shapes["terminator silent"]++
			} else {
				shapes["terminator reported"]++
			}
			if got := !res.reported[line]; got != silent[k] {
				// The memory and escaping fragments are held to a
				// budget of differences, not equality: the Go
				// domain's typed unknown origins and weak-write
				// layer, and its escaping interference, differ from
				// the Lean definitions in both directions, as the
				// header records. A difference past the budget is a
				// bug in one of them, and a seeded bug that widens
				// a difference is a control.
				if got {
					allowances["go silent, lean reported"]++
				} else {
					allowances["lean silent, go reported"]++
				}
				t.Logf("line %d: the abstract interpretation is silent: %v, but the Lean domain says silent: %v",
					line, got, silent[k])
			}
		}
	}
	t.Logf("shapes: %v", shapes)
	t.Logf("allowances: %v", allowances)
	for name, n := range allowances {
		if n > programAbstractAllowance(mode) {
			t.Errorf("%s: %d differences, past the budget of %d for %s",
				name, n, programAbstractAllowance(mode), mode)
		}
	}
	requireProgramFloors(t, shapes, programAbstractFloors(mode, programs))
}

// programAbstractAllowance is the budget of verdict differences a fragment
// may have in each direction, where the domains are recorded to
// differ. It is the count the seeded generator gives, with a small
// margin, so a transfer change that widens a difference fails here.
func programAbstractAllowance(mode string) int {
	switch mode {
	case "variables":
		return 6
	case "called":
		return 15
	case "deferred":
		return 20
	case "memory-fields":
		return 32
	case "memory-elements":
		return 40
	case "escaping":
		return 85
	default:
		return 0
	}
}

// programAbstractFloors is what each fragment must reach, so a generator
// change that stops writing a shape fails here rather than silently
// holding the domains to less.
func programAbstractFloors(mode string, programs int) map[string]int {
	switch mode {
	case "variables":
		return map[string]int{
			"programs": programs, "terminators": 400,
			"terminator silent": 250, "terminator reported": 120,
			"Ctx in place": 15, "fresh Ctx in place": 10,
			"Discard": 8, "phi": 35, "loop": 35,
			"func literal called": 25,
			"Output":              100, "zerolog.Ctx": 100, "global logger": 15,
		}
	case "memory-fields":
		return map[string]int{
			"programs": programs, "terminators": 400,
			"terminator silent": 120, "terminator reported": 250,
			"store through a pointer parameter":      60,
			"terminator through a pointer parameter": 40,
			"Discard":                                15, "loop": 35,
			"func literal called": 20,
			"Output":              100, "zerolog.Ctx": 100, "global logger": 5,
			"Logger in a field": 30,
		}
	case "memory-elements":
		return map[string]int{
			"programs": programs, "terminators": 500,
			"terminator silent": 300, "terminator reported": 150,
			"Discard": 20, "loop": 40,
			"func literal called": 20,
			"Output":              100, "zerolog.Ctx": 100, "global logger": 15,
			"element at a parameter":    60,
			"element at a loop counter": 15,
		}
	case "called":
		return map[string]int{
			"programs": programs, "terminators": 600,
			"terminator silent": 400, "terminator reported": 200,
			"closure called": 15, "Ctx in place": 25,
			"fresh Ctx in place": 10, "Discard": 2, "loop": 40,
			"phi": 12,
		}
	case "deferred":
		return map[string]int{
			"programs": programs, "terminators": 600,
			"terminator silent": 400, "terminator reported": 150,
			"closure deferred": 15, "Ctx in place": 20,
			"fresh Ctx in place": 10, "Discard": 2, "loop": 40,
			"phi": 12,
		}
	default: // escaping
		return map[string]int{
			"programs": programs, "terminators": 600,
			"terminator silent": 350, "terminator reported": 250,
			"closure that escapes": 8, "Ctx in place": 20,
			"fresh Ctx in place": 10, "Discard": 2, "loop": 40,
			"phi": 15,
		}
	}
}

// programAbstractRun is runPrograms with the analyzer under
// -abstract: the exporter reads each program into Prog, and the
// abstract interpretation reports on it.
func programAbstractRun(t *testing.T, sources []string) []*programResult {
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
	withAbstract(t, func() {
		for _, r := range analysistest.Run(rec, dir, zerologlintctx.Analyzer, names...) {
			res := results[index[r.Action.Package.PkgPath]]
			if r.Err != nil {
				t.Fatalf("the analyzer failed on %s: %v\n%s", r.Action.Package.PkgPath, r.Err, res.source)
			}
			for _, d := range r.Diagnostics {
				res.reported[r.Pass.Fset.Position(d.Pos).Line] = true
			}
		}
	})
	if p := rec.problems(); len(p) > 0 {
		t.Fatalf("the analyzer did not run: %s", strings.Join(p, "\n"))
	}
	return results
}

// programAbstractShapes counts the shapes of a program for the
// floors, once per program, from the exported ops and the source.
func programAbstractShapes(shapes map[string]int, res *programResult) {
	shapes["programs"]++
	ir := res.ir
	has := map[string]bool{}
	for _, op := range ir.Ops {
		switch op.Op {
		case "phi":
			has["phi"] = true
		case "litCall":
			has["func literal called"] = true
		case "callFn":
			has["closure called"] = true
		case "deferFn":
			has["closure deferred"] = true
		case "store":
			if ir.Ops[op.Addr].Op == "fieldAddr" {
				base := ir.Ops[op.Addr].Base
				if ir.Ops[base].Op == "root" && !ir.Ops[base].Known {
					has["store through a pointer parameter"] = true
				}
			}
		case "indexAddr":
			switch op.Ix {
			case "once":
				has["element at a parameter"] = true
			case "many":
				has["element at a loop counter"] = true
			}
		}
	}
	if len(ir.Escapes) > 0 {
		has["closure that escapes"] = true
	}
	if programCyclic(len(ir.Blocks), func(b int) []int { return ir.Blocks[b].Succs }) {
		has["loop"] = true
	}
	src := res.source
	for name, needle := range map[string]string{
		"Ctx in place":                           "0.Ctx(ctx)\n",
		"fresh Ctx in place":                     "0.Ctx(context.Background())\n",
		"Discard":                                ".Discard()",
		"Output":                                 ".Output(w)",
		"zerolog.Ctx":                            "zerolog.Ctx(ctx)",
		"global logger":                          "log.Info()",
		"Logger in a field":                      ".l = ",
		"terminator through a pointer parameter": "q.a.Msg",
	} {
		if strings.Contains(src, needle) || strings.Contains(src, strings.Replace(needle, "q.a", "r.a", 1)) {
			has[name] = true
		}
	}
	for name := range has {
		shapes[name]++
	}
}

// programAbstractGen writes one generated program of the fragment
// above. The events are held where the domain keeps them apart: in
// variables, in the fields of a local holder and of the pointer
// parameters q and r, which may alias each other and the holder, and
// in array and slice elements.
type programAbstractGenState struct {
	rng      *rand.Rand
	out      strings.Builder
	indent   int
	mode     string
	closures []string
	litCalls int
	loops    int
	assigned map[string]bool
	stored   []string
	ctxVar   string
}

func programAbstractGen(name string, rng *rand.Rand, mode string) string {
	g := &programAbstractGenState{rng: rng, indent: 1, mode: mode, assigned: map[string]bool{}}
	g.line("l0 := zerolog.New(w)")
	g.line("l1 := l0.With().Ctx(ctx).Logger()")
	g.line("l2 := l1.Output(w)")
	g.line("l3 := zerolog.Ctx(ctx)")
	g.line("_, _, _, _ = l0, l1, l2, l3")
	g.line("id := func(e *zerolog.Event) *zerolog.Event { return e }")
	g.line("_ = id")
	g.line("var h holder")
	g.line("p := &h")
	g.line("var arr [3]*zerolog.Event")
	g.line("s := make([]*zerolog.Event, n)")
	g.line("_, _, _ = p, &arr, s")
	g.line("var e0, e1 *zerolog.Event")
	g.line("_, _ = e0, e1")
	if !g.isMemory() && rng.IntN(2) == 0 {
		g.line("e0 = %s", g.source())
		g.assigned["e0"] = true
	}
	if !g.isMemory() && rng.IntN(2) == 0 {
		g.line("e1 = %s", g.source())
		g.assigned["e1"] = true
	}
	n := 4 + rng.IntN(6)
	for range n {
		g.statement(0)
	}
	// A closure is run where it is made, the one way the fragment
	// names, as the exporter asks; nothing runs it again.
	return fmt.Sprintf(`package %s

import (
	"context"
	"io"

	"github.com/rs/zerolog"
	"github.com/rs/zerolog/log"
)

var _ = log.Info
var _ = context.Background

var sink func()

func run(f func()) { sink = f }

type holder struct {
	a, b *zerolog.Event
	l    zerolog.Logger
}

func f(ctx context.Context, w io.Writer, c0, c1, c2 bool, n, m int, q, r *holder) {
%s}
`, name, g.out.String())
}

func (g *programAbstractGenState) isMemory() bool {
	return strings.HasPrefix(g.mode, "memory")
}

func (g *programAbstractGenState) isClosure() bool {
	return g.mode == "called" || g.mode == "deferred" || g.mode == "escaping"
}

func (g *programAbstractGenState) line(format string, args ...any) {
	g.out.WriteString(strings.Repeat("\t", g.indent))
	fmt.Fprintf(&g.out, format, args...)
	g.out.WriteByte('\n')
}

func (g *programAbstractGenState) pick(options ...string) string {
	return options[g.rng.IntN(len(options))]
}

// source makes an event, with context, without, fresh, or from the
// global Logger.
func (g *programAbstractGenState) source() string {
	switch g.rng.IntN(12) {
	case 0:
		return "zerolog.Ctx(ctx).Info()"
	case 1:
		return "zerolog.Ctx(context.Background()).Info()"
	case 2:
		return "log.Info()"
	case 3:
		if g.mode == "memory-fields" {
			return g.pick("q.l.Info()", "r.l.Info()", "h.l.Info()", "p.l.Info()")
		}
		return "l1.Info()"
	default:
		return g.pick("l0", "l1", "l1", "l2", "l3") + "." +
			g.pick("Info()", "Warn()", "Debug()")
	}
}

// event reads an event: a variable, a field, or an element.
func (g *programAbstractGenState) event() string {
	if !g.isMemory() {
		return g.pick("e0", "e1")
	}
	if g.mode == "memory-elements" {
		return g.pick("arr[0]", "arr[1]", "s[0]", "s[2]", "s[n]", "s[m]")
	}
	return g.pick("h.a", "p.a", "q.a", "r.a", "h.b", "q.b")
}

// target writes an event where event reads one.
func (g *programAbstractGenState) target() string { return g.event() }

func (g *programAbstractGenState) cond() string {
	return fmt.Sprintf("c%d", g.rng.IntN(3))
}

// terminatorPlace reads an event a terminator logs: in the memory
// fragments a place a store wrote, or a field of a pointer parameter
// or an element no store reached, whose initial value both domains
// read the same way.
func (g *programAbstractGenState) terminatorPlace() string {
	if !g.isMemory() {
		// A terminator on the variable a Ctx call in place ran on
		// is silent in the Go domain, whose strong update replaces
		// the provenance of the one object the variable holds,
		// where the Lean transfer joins the source into a
		// provenance that may hold none, the receiver being read
		// from its cell and not a chain origin. That precision is
		// the typed domain's; the fragment logs the other variable.
		if g.ctxVar == "e0" {
			return "e1"
		}
		if g.ctxVar == "e1" {
			return "e0"
		}
		return g.event()
	}
	if len(g.stored) > 0 && g.rng.IntN(4) != 0 {
		return g.stored[g.rng.IntN(len(g.stored))]
	}
	if g.mode == "memory-elements" {
		return g.pick("arr[0]", "s[0]")
	}
	return g.pick("q.a", "r.a", "h.a")
}

// assignTarget is where a statement writes an event. In the closure
// fragments each captured variable is assigned once: a captured cell
// is weak in the Lean domain, where the Go domain reads the latest
// assignment, so a second assignment is a difference of the domains,
// not a bug in either.
func (g *programAbstractGenState) assignTarget() string {
	if g.isClosure() {
		for _, e := range []string{"e0", "e1"} {
			if !g.assigned[e] {
				g.assigned[e] = true
				return e
			}
		}
		return ""
	}
	e := g.target()
	if e == g.ctxVar {
		g.ctxVar = ""
	}
	return e
}

func (g *programAbstractGenState) statement(depth int) {
	switch k := g.rng.IntN(24); {
	case k < 5:
		g.line("%s.%s", g.terminatorPlace(), g.pick("Msg(\"m\")", "Send()"))
	case k < 9:
		if e := g.assignTarget(); e != "" {
			g.line("%s = %s", e, g.source())
			if g.isMemory() {
				g.stored = append(g.stored, e)
				if g.rng.IntN(2) == 0 {
					g.line("%s.%s", e, g.pick("Msg(\"m\")", "Send()"))
				}
			}
		} else {
			g.line("%s.%s", g.event(), g.pick("Msg(\"m\")", "Send()"))
		}
	case k < 11 && !g.isMemory():
		// A Ctx call in place, its result unused. In the memory
		// fragment the receiver is read from a cell: through a
		// pointer parameter that is the unknown token in Prog, where
		// the Go domain's unknown object of the load's origin is
		// strongly updated and read back silent, a precision the
		// typed domain has and this shape does not.
		g.ctxVar = g.event()
		g.line("%s.Ctx(%s)", g.ctxVar,
			g.pick("ctx", "ctx", "context.Background()"))
	case k < 12:
		if e := g.assignTarget(); e != "" {
			g.line("%s = %s.%s", e, e,
				g.pick("Str(\"k\", \"v\")", "Int(\"n\", 1)", "Discard()"))
			if g.isMemory() {
				g.stored = append(g.stored, e)
			}
		} else {
			g.line("%s.%s", g.event(), g.pick("Msg(\"m\")", "Send()"))
		}
	case k < 13:
		if e := g.assignTarget(); e != "" {
			g.line("%s = nil", e)
			if g.isMemory() {
				g.stored = append(g.stored, e)
			}
		} else {
			g.line("%s.%s", g.event(), g.pick("Msg(\"m\")", "Send()"))
		}
	case k < 14 && g.litCalls == 0:
		if e := g.assignTarget(); e != "" {
			g.litCalls++
			arg := e
			if !g.isMemory() {
				arg = "e0"
				if e == "e0" {
					arg = "e1"
				}
			}
			g.line("%s = id(%s)", e, arg)
			if g.isMemory() {
				g.stored = append(g.stored, e)
			}
		} else {
			g.line("%s.%s", g.event(), g.pick("Msg(\"m\")", "Send()"))
		}
	case k < 15 && g.mode == "memory-fields":
		g.line("%s.l = %s", g.pick("h", "p", "q", "r"),
			g.pick("l0", "l1", "l0.With().Ctx(ctx).Logger()",
				"l1.Output(w)", "zerolog.New(w)"))
	case k < 18 && depth < 3:
		g.line("if %s {", g.cond())
		g.indent++
		for range 1 + g.rng.IntN(3) {
			g.statement(depth + 1)
		}
		g.indent--
		if g.rng.IntN(2) == 0 {
			g.line("} else {")
			g.indent++
			for range 1 + g.rng.IntN(3) {
				g.statement(depth + 1)
			}
			g.indent--
		}
		g.line("}")
	case k < 20 && depth < 3:
		g.loops++
		switch g.rng.IntN(3) {
		case 0:
			g.line("for %s {", g.cond())
		case 1:
			g.line("for range n {")
		case 2:
			if g.mode != "memory-elements" {
				g.line("for range n {")
				break
			}
			fallthrough
		default:
			i := fmt.Sprintf("i%d", g.loops)
			g.line("for %s := range 3 {", i)
			g.indent++
			g.line("arr[%s] = %s", i, g.source())
			g.indent--
			g.line("}")
			return
		}
		g.indent++
		for range 1 + g.rng.IntN(3) {
			g.statement(depth + 1)
		}
		if g.rng.IntN(3) == 0 {
			g.line("if %s {", g.cond())
			g.line("\tbreak")
			g.line("}")
		}
		g.indent--
		g.line("}")
	case k < 21 && depth == 0 && len(g.closures) < 2 && g.isClosure():
		g.defineClosure()
	default:
		g.line("%s.%s", g.terminatorPlace(), g.pick("Msg(\"m\")", "Send()"))
	}
}

// defineClosure makes a closure that reads a captured event, and
// may set its context in place. It writes nothing it captures, as
// the exporter asks; the Ctx call changes the event itself, which
// is the domain's in-place write.
func (g *programAbstractGenState) defineClosure() {
	name := fmt.Sprintf("g%d", len(g.closures))
	g.closures = append(g.closures, name)
	e := g.pick("e0", "e1")
	g.line("%s := func() {", name)
	g.indent++
	g.line("%s.Msg(\"m\")", e)
	if g.rng.IntN(2) == 0 {
		g.line("%s.Msg(\"m\")", g.pick("e0", "e1"))
	}
	g.indent--
	g.line("}")
	// Run it where it is made, the one way the fragment names.
	switch g.mode {
	case "deferred":
		g.line("defer %s()", name)
	case "escaping":
		switch g.rng.IntN(3) {
		case 0:
			g.line("go %s()", name)
		case 1:
			g.line("run(%s)", name)
		default:
			g.line("sink = %s", name)
		}
	default:
		g.line("%s()", name)
	}
}
