package zerologlintctx_test

import (
	"fmt"
	"os"
	"path/filepath"
	"sort"
	"strconv"
	"strings"
	"testing"

	"golang.org/x/tools/go/analysis/analysistest"

	"github.com/mpyw/zerologlintctx"
)

// withAbstract runs f with the analyzer's -abstract flag set, and
// restores it after. The flag is a package-level variable of the
// analyzer, so tests that set it must not run in parallel. The
// round and object caps are failures under it, as in the oracle
// run: a fixture run that hits a cap has not reached the
// fixpoint its verdicts are read from.
//
//declscope:shared // lean_abstract_test.go runs the analyzer under -abstract by it
func withAbstract(t *testing.T, f func()) {
	t.Helper()
	t.Setenv("ZLC_ABSTRACT_REQUIRE_UNCAPPED", "1")
	withAbstractFlag(t, f)
}

// withAbstractFlag is withAbstract without the cap failure, for
// the capped fallback test, which lowers the cap on purpose.
func withAbstractFlag(t *testing.T, f func()) {
	t.Helper()
	if err := zerologlintctx.Analyzer.Flags.Set("abstract", "true"); err != nil {
		t.Fatal(err)
	}
	defer func() {
		if err := zerologlintctx.Analyzer.Flags.Set("abstract", "false"); err != nil {
			t.Fatal(err)
		}
	}()
	f()
}

// TestAbstractIssues runs the abstract interpretation of #454 on
// the shapes of the open issues it is for (#431, #438, #441, #442,
// #446, #447, #448, #453), under testdata/src/zerologabstract.
// TestAbstractCappedFallback lowers the round cap to one: the
// fixpoint cannot converge, so every terminator is reported
// rather than judged silent on a state below the fixpoint.
func TestAbstractCappedFallback(t *testing.T) {
	t.Setenv("ZLC_ABSTRACT_MAX_ROUNDS", "1")
	withAbstractFlag(t, func() {
		analysistest.Run(t, analysistest.TestData(), zerologlintctx.Analyzer, "zerologabstract/capped")
	})
}

// TestAbstractCappedFailsWhenRequired lowers the round cap to
// one under the gate setting every other abstract fixture and
// oracle run takes: reaching the cap is an analyzer error, not
// a fallback verdict.
func TestAbstractCappedFailsWhenRequired(t *testing.T) {
	t.Setenv("ZLC_ABSTRACT_MAX_ROUNDS", "1")
	withAbstract(t, func() {
		rec := &abstractRecorder{}
		results := analysistest.Run(rec, analysistest.TestData(), zerologlintctx.Analyzer, "zerologabstract/capped")
		for _, r := range results {
			if r.Err != nil {
				return
			}
		}
		t.Error("the capped analysis did not fail under ZLC_ABSTRACT_REQUIRE_UNCAPPED")
	})
}

func TestAbstractIssues(t *testing.T) {
	withAbstract(t, func() {
		analysistest.Run(t, analysistest.TestData(), zerologlintctx.Analyzer, "zerologabstract/issues")
	})
}

// abstractRecorder keeps what analysistest says went wrong, instead
// of failing the test: the shadow diff compares diagnostics, and
// the want comments are the current analyzer's.
type abstractRecorder struct{ messages []string }

func (r *abstractRecorder) Errorf(format string, args ...any) {
	r.messages = append(r.messages, fmt.Sprintf(format, args...))
}

// TestAbstractShadowDiff diffs the diagnostics of the current
// analyzer and the abstract interpretation on every fixture
// package, and classifies each difference by the markers in the
// fixture: a LIMITATION comment or an issue number near the line,
// or the name of the function it is in. It runs only when
// ZLC_ABSTRACT_SHADOW is set, and writes the diff to
// ZLC_ABSTRACT_SHADOW_OUT when that is set, else to the test log.
// It is the measurement of step 3 of docs/REDESIGN.md, not a check:
// a difference is classified, not failed.
func TestAbstractShadowDiff(t *testing.T) {
	if os.Getenv("ZLC_ABSTRACT_SHADOW") == "" {
		t.Skip("set ZLC_ABSTRACT_SHADOW=1 to diff the abstract interpretation against the current analyzer")
	}
	testdata := analysistest.TestData()
	entries, err := os.ReadDir(filepath.Join(testdata, "src", "zerolog"))
	if err != nil {
		t.Fatal(err)
	}
	var patterns []string
	for _, e := range entries {
		if e.IsDir() {
			patterns = append(patterns, "zerolog/"+e.Name())
		}
	}
	sort.Strings(patterns)
	collect := func() map[string]bool {
		rec := &abstractRecorder{}
		found := make(map[string]bool)
		for _, r := range analysistest.Run(rec, testdata, zerologlintctx.Analyzer, patterns...) {
			if r.Err != nil {
				t.Fatalf("analyzer failed on %s: %v", r.Action.Package.PkgPath, r.Err)
			}
			for _, d := range r.Diagnostics {
				pos := r.Pass.Fset.Position(d.Pos)
				rel, err := filepath.Rel(filepath.Join(testdata, "src"), pos.Filename)
				if err != nil {
					rel = pos.Filename
				}
				found[fmt.Sprintf("%s:%d:%d: %s", filepath.ToSlash(rel), pos.Line, pos.Column, d.Message)] = true
			}
		}
		return found
	}
	old := collect()
	var abstract map[string]bool
	withAbstract(t, func() { abstract = collect() })

	var lines []string
	counts := make(map[string]int)
	classify := func(diag string) string {
		parts := strings.SplitN(diag, ":", 3)
		if len(parts) < 3 {
			return "unclassified"
		}
		line, err := strconv.Atoi(parts[1])
		if err != nil {
			return "unclassified"
		}
		src, err := os.ReadFile(filepath.Join(testdata, "src", filepath.FromSlash(parts[0])))
		if err != nil {
			return "unclassified"
		}
		srcLines := strings.Split(string(src), "\n")
		for i := line - 1; i >= 0 && i >= line-20; i-- {
			text := srcLines[i]
			if strings.Contains(text, "LIMITATION") {
				return "limitation marker"
			}
			if strings.HasPrefix(text, "func ") {
				name := strings.TrimPrefix(text, "func ")
				if strings.HasPrefix(name, "limitation") || strings.Contains(name, "Limitation") {
					return "limitation marker"
				}
				break
			}
		}
		return "unclassified"
	}
	for diag := range abstract {
		if !old[diag] {
			class := classify(diag)
			counts["new only / "+class]++
			lines = append(lines, "new only\t"+class+"\t"+diag)
		}
	}
	for diag := range old {
		if !abstract[diag] {
			class := classify(diag)
			counts["old only / "+class]++
			lines = append(lines, "old only\t"+class+"\t"+diag)
		}
	}
	sort.Strings(lines)
	var b strings.Builder
	fmt.Fprintf(&b, "current diagnostics: %d\nabstract diagnostics: %d\n", len(old), len(abstract))
	for _, class := range []string{
		"new only / limitation marker", "new only / unclassified",
		"old only / limitation marker", "old only / unclassified",
	} {
		fmt.Fprintf(&b, "%s: %d\n", class, counts[class])
	}
	for _, line := range lines {
		b.WriteString(line + "\n")
	}
	if out := os.Getenv("ZLC_ABSTRACT_SHADOW_OUT"); out != "" {
		if err := os.WriteFile(out, []byte(b.String()), 0o600); err != nil {
			t.Fatal(err)
		}
	} else {
		t.Log("\n" + b.String())
	}
}
