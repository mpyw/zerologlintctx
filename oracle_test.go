//go:build oracle

// The oracle runs the programs that the Lean differential tests generate on
// zerolog itself, and holds the analyzer to what the runs log. The Lean model
// mirrors the guards of the analyzer, so it can share a mistake with them;
// a run cannot.
//
//declscope:namespace oracle

package zerologlintctx_test

import (
	"bytes"
	"context"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"maps"
	"math/rand/v2"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strconv"
	"strings"
	"testing"
	"time"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/analysis/checker"
	"golang.org/x/tools/go/packages"

	"github.com/mpyw/zerologlintctx"
)

// oracleShape is a kind of generated program, with the least that its
// programs must have of each kind of terminator, so that the oracle does not
// go vacuous when a generator changes.
type oracleShape struct {
	name     string
	programs int
	source   func(i int, pkg string) string
	floors   map[string]int
}

// oracleShapes are the generators of TestProgramAgreesWithLean, with the same
// seeds, so the first programs of each are the ones that test holds to the
// model, and the generator of TestCtxInPlaceAgreesWithLean.
func oracleShapes() []oracleShape {
	gen := func(seed uint64, opts genOptions) func(int, string) string {
		rng := rand.New(rand.NewPCG(seed, 11))
		return func(_ int, pkg string) string { return genProgram(pkg, rng, opts) }
	}
	inPlace := func(i int, pkg string) string { return inPlaceProgram(pkg).Example(i) }
	// Each floor is about three quarters of what the shape has at its seed.
	floors := func(terminators, lost, kept int) map[string]int {
		return map[string]int{"terminators": terminators, "lost": lost, "kept": kept}
	}
	return []oracleShape{
		{"plain", 1000, gen(7, genOptions{}), floors(4180, 1200, 660)},
		{"func literals", 1000, gen(17, genOptions{literals: true}), floors(2000, 590, 330)},
		{"memory", 1000, gen(23, genOptions{stores: true}), floors(3220, 540, 630)},
		{"closures", 1000, gen(29, genOptions{closures: true}), floors(5550, 1550, 900)},
		{"deferred closures", 1000, gen(31, genOptions{closures: true, deferred: true}), floors(5700, 1480, 900)},
		{"closures that escape", 1000, gen(37, genOptions{closures: true, deferred: true, escapes: true}), floors(6290, 1800, 820)},
		{"Ctx calls", 1000, gen(13, genOptions{ctxCalls: true}), floors(2290, 650, 400)},
		{"Discard", 1000, gen(41, genOptions{discard: true}), floors(4280, 1150, 640)},
		{"Ctx in place", 1000, inPlace, floors(2580, 900, 1000)},
		// The model has no program that mixes these, so no Lean test
		// generates them, but a run needs no model.
		{"mixed", 1000, gen(43, genOptions{ctxCalls: true, literals: true, stores: true, discard: true}), floors(1430, 210, 270)},
		{"mixed closures", 1000, gen(47, genOptions{closures: true, deferred: true, escapes: true, discard: true}), floors(6120, 1500, 910)},
	}
}

// oracleKnownMisses are the terminators that a run logs without the context,
// and that the analyzer is silent on, each with the issue that tracks it. A
// key is the shape, the package, a hash of its source and the line. An entry
// that no longer matches a miss fails the test, so a fix removes it.
var oracleKnownMisses = map[string]int{}

var (
	oracleTerminator = regexp.MustCompile(`\.(Msg\("[^"]*"\)|Send\(\))$`)
	oracleLoop       = regexp.MustCompile(`^(\s*)for (c\d) \{$`)
	oracleSiteMsg    = regexp.MustCompile(`\.Msg\("(p\d+:\d+)"\)`)
)

// oracleInstrument makes a generated program runnable and observable, line
// for line:
//
//   - each terminator becomes Msg with a message that names its line, which
//     the hook reads, since a deferred call runs at a line of its own;
//   - a loop on a condition, which a run would never leave, runs at most
//     oracleLoops times;
//   - a Logger from zerolog.New logs through the hook.
func oracleInstrument(pkg, src string) string {
	lines := strings.Split(src, "\n")
	loops := 0
	for i, l := range lines {
		l = strings.ReplaceAll(l, "zerolog.New(w)", "zerolog.New(w).Hook(oracleHook)")
		if m := oracleLoop.FindStringSubmatch(l); m != nil {
			l = fmt.Sprintf("%sfor oracleI%d := 0; %s && oracleI%d < oracleLoops; oracleI%d++ {", m[1], loops, m[2], loops, loops)
			loops++
		}
		lines[i] = oracleTerminator.ReplaceAllString(l, fmt.Sprintf(`.Msg("%s:%d")`, pkg, i+1))
	}
	return strings.Join(lines, "\n")
}

// oracleRunFile is the file that runs the function f of a generated package
// on an input, and the inputs it is run on.
func oracleRunFile(pkg, src string) string {
	var b strings.Builder
	fmt.Fprintf(&b, "package %s\n\nimport (\n\t\"context\"\n\t\"io\"\n\n\t\"example.com/oracle/rec\"\n)\n\n", pkg)
	b.WriteString("var _ = io.Discard\n\nvar oracleHook rec.Hook\n\nvar oracleLoops int\n\n")
	b.WriteString("func Run(ctx context.Context, in rec.Input) {\n\toracleLoops = in.Loops\n")
	inputs := "rec.Inputs([]int{0, 1, 2, 3}, []int{0}, []int{0})"
	switch {
	case strings.Contains(src, "q *holder"):
		b.WriteString("\tq := &holder{}\n\tq.a, q.b, q.l = rec.Held(ctx, in.Q)\n")
		b.WriteString("\tf(ctx, io.Discard, in.C0, in.C1, in.C2, in.N, in.M, q)\n")
		inputs = "rec.Inputs([]int{0, 1, 2, 3}, []int{0, 1, 2}, []int{0, 1, 2})"
	case strings.Contains(src, "w io.Writer"):
		b.WriteString("\tf(ctx, io.Discard, in.C0, in.C1, in.C2, in.N)\n")
	default:
		b.WriteString("\tf(ctx, in.C0, in.C1, in.C2)\n")
		inputs = "rec.Inputs([]int{0}, []int{0}, []int{0})"
	}
	if strings.Contains(src, "var sink func()") {
		// A closure that is stored or passed on may run once f returns.
		b.WriteString("\tif s := sink; s != nil {\n\t\tsink = nil\n\t\ts()\n\t}\n")
	}
	fmt.Fprintf(&b, "}\n\nvar Inputs = %s\n", inputs)
	return b.String()
}

// oracleSite is what the runs logged at one terminator (rec.Site).
type oracleSite struct {
	With    int    `json:"with"`
	Without int    `json:"without"`
	Panic   int    `json:"panic"`
	Lost    string `json:"lost"`
}

// oracleEnv is the environment of each go command on the module of the
// programs: zerolog comes from the module cache, and nothing from the network.
func oracleEnv() []string {
	return append(os.Environ(), "GOFLAGS=-mod=mod", "GOPROXY=off", "GOWORK=off")
}

// oracleWriteModule writes the module of the programs to dir: zerolog at the
// version the Lean port was read from, the recorder, the packages and the
// main package that runs them. It returns the instrumented sources, by
// package.
func oracleWriteModule(t *testing.T, dir string, shape oracleShape) map[string]string {
	t.Helper()
	write := func(rel string, data []byte) {
		path := filepath.Join(dir, rel)
		if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(path, data, 0o600); err != nil {
			t.Fatal(err)
		}
	}
	read := func(path string) []byte {
		data, err := os.ReadFile(path)
		if err != nil {
			t.Fatal(err)
		}
		return data
	}
	pin := filepath.Join("internal", "zerologapi", "testdata", "zerolog")
	gomod := regexp.MustCompile(`(?m)^module .*$`).ReplaceAll(read(filepath.Join(pin, "go.mod")), []byte("module example.com/oracle"))
	write("go.mod", gomod)
	write("go.sum", read(filepath.Join(pin, "go.sum")))
	oracleCopyZerolog(t, dir)
	write("rec/rec.go", read(filepath.Join("testdata", "oracle", "rec", "rec.go")))

	sources := map[string]string{}
	var imports, programs strings.Builder
	for i := range oraclePrograms(t, shape) {
		pkg := fmt.Sprintf("p%04d", i)
		src := oracleInstrument(pkg, shape.source(i, pkg))
		sources[pkg] = src
		write(pkg+"/a.go", []byte(src))
		write(pkg+"/run.go", []byte(oracleRunFile(pkg, src)))
		fmt.Fprintf(&imports, "\t%q\n", "example.com/oracle/"+pkg)
		fmt.Fprintf(&programs, "\t\t{Run: %s.Run, Inputs: %s.Inputs},\n", pkg, pkg)
	}
	write("main/main.go", fmt.Appendf(nil, "package main\n\nimport (\n\t\"fmt\"\n\t\"os\"\n\n\t\"example.com/oracle/rec\"\n%s)\n\n"+
		"func main() {\n\terr := rec.Main(os.Stdout, []rec.Program{\n%s\t})\n\tif err != nil {\n\t\tfmt.Fprintln(os.Stderr, err)\n\t\tos.Exit(1)\n\t}\n}\n",
		imports.String(), programs.String()))
	return sources
}

// oracleCopyZerolog copies zerolog from the module cache into dir, and
// replaces the module with the copy. In the copy, putEvent (event.go) does
// nothing. zerolog resets an event once it is sent, and puts it back in a
// pool that a later call takes it from, so that a terminator on an event
// already sent logs nothing, or logs another event, and a chain call on it
// panics. The generated programs send an event more than once, and the
// analyzer reads an event as a value that keeps its context, so the copy
// keeps the event as it was. The rest is zerolog's code.
func oracleCopyZerolog(t *testing.T, dir string) {
	t.Helper()
	list := exec.Command("go", "list", "-m", "-f", "{{.Dir}}", "github.com/rs/zerolog")
	list.Dir, list.Env = dir, oracleEnv()
	out, err := list.Output()
	if err != nil {
		t.Fatalf("zerolog is not in the module cache: %v", err)
	}
	copied := filepath.Join(dir, "zerolog")
	if err := os.CopyFS(copied, os.DirFS(strings.TrimSpace(string(out)))); err != nil {
		t.Fatal(err)
	}
	event := filepath.Join(copied, "event.go")
	src, err := os.ReadFile(event)
	if err != nil {
		t.Fatal(err)
	}
	const decl = "func putEvent(e *Event) {\n"
	if !bytes.Contains(src, []byte(decl)) {
		t.Fatalf("%s has no %q", event, decl)
	}
	src = bytes.Replace(src, []byte(decl), []byte(decl+"\tif e != nil {\n\t\treturn\n\t}\n"), 1)
	if err := os.WriteFile(event, src, 0o600); err != nil {
		t.Fatal(err)
	}
	gomod := filepath.Join(dir, "go.mod")
	mod, err := os.ReadFile(gomod)
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(gomod, append(mod, "\nreplace github.com/rs/zerolog => ./zerolog\n"...), 0o600); err != nil {
		t.Fatal(err)
	}
}

// oraclePrograms is how many programs of shape to run: ZLC_ORACLE_PROGRAMS
// when it is set, to look for misses on more programs than CI runs.
func oraclePrograms(t *testing.T, shape oracleShape) int {
	t.Helper()
	env := os.Getenv("ZLC_ORACLE_PROGRAMS")
	if env == "" {
		return shape.programs
	}
	n, err := strconv.Atoi(env)
	if err != nil || n <= 0 {
		t.Fatalf("ZLC_ORACLE_PROGRAMS is %q, not a positive number", env)
	}
	return n
}

// oracleAnalyze runs the analyzer on the packages of the programs, and
// returns the terminators it reports, as package:line.
func oracleAnalyze(t *testing.T, dir string) map[string]bool {
	t.Helper()
	cfg := &packages.Config{Mode: packages.LoadAllSyntax, Dir: dir, Env: oracleEnv()}
	pkgs, err := packages.Load(cfg, "./p...")
	if err != nil {
		t.Fatal(err)
	}
	if packages.PrintErrors(pkgs) > 0 {
		t.Fatal("the programs do not load")
	}
	graph, err := checker.Analyze([]*analysis.Analyzer{zerologlintctx.Analyzer}, pkgs, nil)
	if err != nil {
		t.Fatal(err)
	}
	reported := map[string]bool{}
	for _, act := range graph.Roots {
		if act.Err != nil {
			t.Fatalf("the analyzer failed on %s: %v", act.Package.PkgPath, act.Err)
		}
		for _, d := range act.Diagnostics {
			pos := act.Package.Fset.Position(d.Pos)
			if filepath.Base(pos.Filename) != "a.go" {
				t.Errorf("a report outside the generated function: %s: %s", pos, d.Message)
				continue
			}
			reported[fmt.Sprintf("%s:%d", act.Package.Name, pos.Line)] = true
		}
	}
	return reported
}

// oracleRun builds the programs once, runs each on each of its inputs, and
// returns what each terminator logged, by package:line.
func oracleRun(t *testing.T, dir string) map[string]oracleSite {
	t.Helper()
	bin := filepath.Join(dir, "oracle.bin")
	build := exec.Command("go", "build", "-o", bin, "./main")
	build.Dir, build.Env = dir, oracleEnv()
	if out, err := build.CombinedOutput(); err != nil {
		t.Fatalf("the programs do not build: %v\n%s", err, out)
	}
	ctx, cancel := context.WithTimeout(t.Context(), 10*time.Minute)
	defer cancel()
	var stdout, stderr bytes.Buffer
	run := exec.CommandContext(ctx, bin)
	run.Stdout, run.Stderr = &stdout, &stderr
	if err := run.Run(); err != nil {
		t.Fatalf("the programs did not run: %v\n%s", err, stderr.String())
	}
	var sites map[string]oracleSite
	if err := json.Unmarshal(stdout.Bytes(), &sites); err != nil {
		t.Fatal(err)
	}
	return sites
}

// TestOracle runs generated programs, with a zerolog hook that records, at
// each terminator, whether the event carries the context of the run, and
// holds the analyzer to what the runs log.
//
//   - A terminator that some run logs without the context must be reported,
//     unless only a panic runs it so (the known limitation "Panics"), or
//     oracleKnownMisses names it.
//   - A report on a terminator that every run logs with the context is a
//     false report. It is counted, and does not fail the test: a run is a
//     sample of the paths, and the analyzer does not promise none.
//
// It prints the miss and false-report rates of each shape.
func TestOracle(t *testing.T) {
	// ZLC_ORACLE_ABSTRACT=1 holds the abstract interpretation of
	// #454 to the runs instead of the current analyzer: the gate
	// measurement of docs/REDESIGN.md, step 5.
	if os.Getenv("ZLC_ORACLE_ABSTRACT") != "" {
		// The round and object caps are failures here, as
		// in the fixture runs: an oracle rate read from a
		// capped fixpoint is not the gate measurement.
		t.Setenv("ZLC_ABSTRACT_REQUIRE_UNCAPPED", "1")
		if err := zerologlintctx.Analyzer.Flags.Set("abstract", "true"); err != nil {
			t.Fatal(err)
		}
		defer func() {
			if err := zerologlintctx.Analyzer.Flags.Set("abstract", "false"); err != nil {
				t.Fatal(err)
			}
		}()
	}
	used := map[string]bool{}
	var table []string
	shapes := oracleShapes()
	for _, shape := range shapes {
		t.Run(shape.name, func(t *testing.T) {
			counts := checkOracle(t, shape, used)
			table = append(table, oracleRates(shape.name, counts))
			for name, floor := range shape.floors {
				if counts[name] < floor {
					t.Errorf("%s: %d, below its floor of %d", name, counts[name], floor)
				}
			}
		})
	}
	if len(table) == len(shapes) && os.Getenv("ZLC_ORACLE_PROGRAMS") == "" {
		for key, issue := range oracleKnownMisses {
			if !used[key] {
				t.Errorf("oracleKnownMisses has %s (#%d), which is no longer missed", key, issue)
			}
		}
	}
	t.Logf("rates by shape:\n%s", strings.Join(table, "\n"))
}

// checkOracle runs one shape, fails t on each miss, and counts its
// terminators.
func checkOracle(t *testing.T, shape oracleShape, used map[string]bool) map[string]int {
	dir := t.TempDir()
	sources := oracleWriteModule(t, dir, shape)
	reported := oracleAnalyze(t, dir)
	sites := oracleRun(t, dir)

	counts := map[string]int{"programs": len(sources)}
	for _, pkg := range slices.Sorted(maps.Keys(sources)) {
		src := sources[pkg]
		sum := sha256.Sum256([]byte(src))
		for _, m := range oracleSiteMsg.FindAllStringSubmatch(src, -1) {
			site := m[1]
			s, logged := sites[site]
			r := reported[site]
			delete(reported, site)
			counts["terminators"]++
			if r {
				counts["reported"]++
			}
			switch {
			case s.Without > 0 && r:
				counts["lost"]++
			case s.Without > 0:
				counts["lost"]++
				line := strings.TrimPrefix(site, pkg+":")
				key := fmt.Sprintf("%s/%s/%s:%s", shape.name, pkg, hex.EncodeToString(sum[:4]), line)
				if _, ok := oracleKnownMisses[key]; ok {
					used[key] = true
					counts["missed, known"]++
					continue
				}
				counts["missed"]++
				t.Errorf("%s: line %s logs without the context, on input %s, and the analyzer is silent\n%s",
					key, line, s.Lost, oracleNumbered(src))
			case s.Panic > 0:
				counts["lost in a panic only"]++
				if !r {
					counts["lost in a panic only, silent"]++
				}
			case logged:
				counts["kept"]++
				if r {
					counts["false report"]++
				}
			default:
				counts["never logged"]++
				if r {
					counts["never logged, reported"]++
				}
			}
		}
	}
	for site := range reported {
		t.Errorf("a report on %s, which is no terminator", site)
	}
	t.Logf("counts: %v", counts)
	return counts
}

// oracleRates is a line of the table of rates: the share of the terminators
// that lose the context that the analyzer misses, and the share of those that
// keep it that it reports.
func oracleRates(name string, c map[string]int) string {
	pct := func(n, of int) string {
		if of == 0 {
			return "  -  "
		}
		return fmt.Sprintf("%5.1f%%", 100*float64(n)/float64(of))
	}
	missed := c["missed"] + c["missed, known"]
	return fmt.Sprintf("%-22s terminators %5d  lost %5d  missed %4d %s  kept %5d  false reports %4d %s  panic only %3d  never logged %4d",
		name, c["terminators"], c["lost"], missed, pct(missed, c["lost"]),
		c["kept"], c["false report"], pct(c["false report"], c["kept"]),
		c["lost in a panic only"], c["never logged"])
}

// oracleNumbered numbers the lines of src.
func oracleNumbered(src string) string {
	var b strings.Builder
	for i, l := range strings.Split(src, "\n") {
		fmt.Fprintf(&b, "%4d  %s\n", i+1, l)
	}
	return b.String()
}
