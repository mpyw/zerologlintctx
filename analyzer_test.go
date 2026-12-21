package zerologlintctx_test

import (
	"fmt"
	"math"
	"os"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
	"time"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/analysis/analysistest"

	"github.com/mpyw/zerologlintctx"
)

// TestZerolog runs each fixture package under testdata/src/zerolog as its
// own subtest, so a compile error in one leaves the others running.
func TestZerolog(t *testing.T) {
	testdata := analysistest.TestData()
	entries, err := os.ReadDir(filepath.Join(testdata, "src", "zerolog"))
	if err != nil {
		t.Fatal(err)
	}
	for _, e := range entries {
		if !e.IsDir() {
			continue
		}
		t.Run(e.Name(), func(t *testing.T) {
			analysistest.Run(t, testdata, zerologlintctx.Analyzer, "zerolog/"+e.Name())
		})
	}
}

func TestFileFilter(t *testing.T) {
	testdata := analysistest.TestData()
	// Tests that generated files are skipped
	analysistest.Run(t, testdata, zerologlintctx.Analyzer, "filefilter")
}

func TestLineDirective(t *testing.T) {
	testdata := analysistest.TestData()
	// Tests that //line directives do not break ignore directives or generated file skipping
	analysistest.Run(t, testdata, zerologlintctx.Analyzer, "linedirective")
}

// TestManyCallsOnOneLogger checks a function with thousands of log calls on
// one local logger, whose address every Info call takes. Finding the stores
// of that logger again for each call took time cubic in their number (#99):
// over a minute for this function, against well under a second now.
func TestManyCallsOnOneLogger(t *testing.T) {
	const calls = 3000
	dir := t.TempDir()
	if err := os.CopyFS(filepath.Join(dir, "src"), os.DirFS(filepath.Join(analysistest.TestData(), "src"))); err != nil {
		t.Fatal(err)
	}
	var src strings.Builder
	src.WriteString("package manycalls\n\nimport (\n\t\"context\"\n\n\t\"github.com/rs/zerolog\"\n)\n\n")
	src.WriteString("func f(ctx context.Context, l zerolog.Logger) {\n\tl = l.With().Str(\"k\", \"v\").Logger()\n")
	for range calls {
		src.WriteString("\tl.Info().Msg(\"x\") // want `zerolog call chain missing .Ctx\\(ctx\\)`\n")
	}
	src.WriteString("}\n")
	pkgDir := filepath.Join(dir, "src", "manycalls")
	if err := os.MkdirAll(pkgDir, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(pkgDir, "a.go"), []byte(src.String()), 0o600); err != nil {
		t.Fatal(err)
	}

	done := make(chan struct{})
	go func() {
		defer close(done)
		analysistest.Run(t, dir, zerologlintctx.Analyzer, "manycalls")
	}()
	select {
	case <-done:
	case <-time.After(30 * time.Second):
		t.Fatalf("checking %d log calls on one logger took over 30s", calls)
	}
}

// TestManyFuncLiteralsCallingEachOther checks a ring of 30 func literals
// that call each other, and 12 that each call all the others. A summary that
// read one still in progress was found again on every pass over the one that
// reads it, which took time exponential in their number: over a minute for a
// ring of 26, and over 9 minutes for 10 that call each other. Each group is
// now walked as one, which takes well under a second for both.
func TestManyFuncLiteralsCallingEachOther(t *testing.T) {
	const ring, full = 30, 12
	dir := t.TempDir()
	if err := os.CopyFS(filepath.Join(dir, "src"), os.DirFS(filepath.Join(analysistest.TestData(), "src"))); err != nil {
		t.Fatal(err)
	}
	var src strings.Builder
	src.WriteString("package manyliterals\n\nimport (\n\t\"context\"\n\n\t\"github.com/rs/zerolog\"\n)\n")
	for _, k := range []int{ring, full} {
		names := make([]string, k)
		for i := range k {
			names[i] = fmt.Sprintf("f%d", i)
		}
		fmt.Fprintf(&src, "\nfunc run%d(ctx context.Context, logger zerolog.Logger, n int) {\n", k)
		fmt.Fprintf(&src, "\tvar %s func(e *zerolog.Event, n int) *zerolog.Event\n", strings.Join(names, ", "))
		for i := range k {
			fmt.Fprintf(&src, "\t%s = func(e *zerolog.Event, n int) *zerolog.Event {\n\t\tswitch n %% %d {\n", names[i], k+1)
			for j := range k {
				if j != i && (k == full || j == (i+1)%k) {
					fmt.Fprintf(&src, "\t\tcase %d:\n\t\t\treturn %s(e, n-1)\n", j+1, names[j])
				}
			}
			src.WriteString("\t\t}\n\t\treturn e\n\t}\n")
		}
		src.WriteString("\t_ = f0(logger.Info(), n)\n")
		src.WriteString("\tf0(logger.Info().Ctx(ctx), n).Msg(\"x\")\n")
		src.WriteString("\tf0(logger.Info(), n).Msg(\"x\") // want `zerolog call chain missing .Ctx\\(ctx\\)`\n}\n")
	}
	pkgDir := filepath.Join(dir, "src", "manyliterals")
	if err := os.MkdirAll(pkgDir, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(pkgDir, "a.go"), []byte(src.String()), 0o600); err != nil {
		t.Fatal(err)
	}

	done := make(chan struct{})
	go func() {
		defer close(done)
		analysistest.Run(t, dir, zerologlintctx.Analyzer, "manyliterals")
	}()
	select {
	case <-done:
	case <-time.After(60 * time.Second):
		t.Fatalf("checking a ring of %d func literals and %d that call each other took over 60s", ring, full)
	}
}

// TestManyClosuresOverUpdatedLogger checks functions with many closures,
// called on the spot and deferred, that log with a captured logger updated
// as many times. Each closure traced the updates of the function again, with
// a search of the control flow for each store, which took time over cubic in
// their number (#160): minutes for 800 of each. Four times the closures must
// take less than 32 times as long: quadratic gives 16, and the check takes
// 13 to 15 times as long, with -race or not; a Checker for each function, as
// before #160 was fixed, takes 48 times as long. A limit on the time itself
// fails on a slow runner alone. The two sizes take turns, and each keeps its
// least time, so that load from other tests slows both alike.
func TestManyClosuresOverUpdatedLogger(t *testing.T) {
	const n = 50
	checkSmall, checkLarge := analyzerClosuresOverUpdatedLogger(t, n), analyzerClosuresOverUpdatedLogger(t, 4*n)
	small, large := time.Duration(math.MaxInt64), time.Duration(math.MaxInt64)
	for range 5 {
		small = min(small, checkSmall())
		large = min(large, checkLarge())
	}
	t.Logf("%d closures: %v; %d closures: %v", n, small, 4*n, large)
	if large > 32*small {
		t.Errorf("checking %d closures takes %v, and %d takes %v: more than quadratic", n, small, 4*n, large)
	}
}

// analyzerClosuresOverUpdatedLogger checks a package of n closures over a
// logger updated n times, and returns a function that checks it again and
// gives the time the check took. Loading the package is left out of that
// time.
func analyzerClosuresOverUpdatedLogger(t *testing.T, n int) func() time.Duration {
	t.Helper()
	dir := t.TempDir()
	if err := os.CopyFS(filepath.Join(dir, "src"), os.DirFS(filepath.Join(analysistest.TestData(), "src"))); err != nil {
		t.Fatal(err)
	}
	var src strings.Builder
	src.WriteString("package manyclosures\n\nimport (\n\t\"context\"\n\n\t\"github.com/rs/zerolog\"\n)\n\n")
	for _, kind := range []string{"", "defer "} {
		fmt.Fprintf(&src, "func f%d(ctx context.Context, l zerolog.Logger, c []bool) {\n\tlc := l.With().Ctx(ctx).Logger()\n", len(kind))
		for i := range n {
			fmt.Fprintf(&src, "\t%sfunc() { lc.Info().Msg(\"x\") }()\n\tif c[%d] {\n\t\tlc = lc.With().Str(\"k\", \"v\").Logger()\n\t}\n", kind, i)
		}
		src.WriteString("}\n\n")
	}
	pkgDir := filepath.Join(dir, "src", "manyclosures")
	if err := os.MkdirAll(pkgDir, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(pkgDir, "a.go"), []byte(src.String()), 0o600); err != nil {
		t.Fatal(err)
	}

	// The analyzer keeps the pass it ran on, to run on it again. The
	// package has nothing to report, so a run after the first reports
	// nothing either.
	var pass *analysis.Pass
	keep := *zerologlintctx.Analyzer
	keep.Run = func(p *analysis.Pass) (any, error) {
		pass = p
		return zerologlintctx.Analyzer.Run(p)
	}
	analysistest.Run(t, dir, &keep, "manyclosures")
	if pass == nil {
		t.Fatalf("the analyzer did not run on %d closures", n)
	}
	return func() time.Duration {
		runtime.GC()
		start := time.Now()
		if _, err := zerologlintctx.Analyzer.Run(pass); err != nil {
			t.Fatal(err)
		}
		return time.Since(start)
	}
}
