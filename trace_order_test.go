package zerologlintctx_test

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"golang.org/x/tools/go/analysis/analysistest"

	"github.com/mpyw/zerologlintctx"
)

// traceOrderPrograms are loops that feed a call of a func literal its own
// result, with a terminator before and after each call. Each line that ends
// with "// T" is a terminator, of the form `e.Msg("x") // T`, and every event
// that reaches one has context.
var traceOrderPrograms = []string{
	// #408: the func literal returns its parameter
	`func f(ctx context.Context, logger zerolog.Logger, n int) {
	id := func(e *zerolog.Event) *zerolog.Event { return e }
	_ = id(logger.Info())
	l := logger.With().Ctx(ctx).Logger()
	e := l.Info()
	for range n {
		e.Msg("x") // T
		e = id(e)
	}
	e.Msg("x") // T
}`,
	// #441: through a struct
	`type holder struct{ e *zerolog.Event }

func f(ctx context.Context, logger zerolog.Logger, n int) {
	id := func(e *zerolog.Event) *zerolog.Event { h := holder{e}; return h.e }
	_ = id(logger.Info())
	l := logger.With().Ctx(ctx).Logger()
	e := l.Info()
	for range n {
		e.Msg("x") // T
		e = id(e)
	}
	e.Msg("x") // T
}`,
	// #441: through another func literal, a Phi, and a recursive call
	`func f(ctx context.Context, logger zerolog.Logger, n int, c bool) {
	inner := func(e *zerolog.Event) *zerolog.Event { return e }
	outer := func(e *zerolog.Event) *zerolog.Event { return inner(e) }
	phi := func(e *zerolog.Event) *zerolog.Event {
		x := e
		if c {
			x = e.Str("k", "v")
		}
		return x
	}
	var rec func(e *zerolog.Event, n int) *zerolog.Event
	rec = func(e *zerolog.Event, n int) *zerolog.Event {
		if n == 0 {
			return e
		}
		return rec(e, n-1)
	}
	_ = outer(logger.Info())
	_ = phi(logger.Info())
	_ = rec(logger.Info(), n)
	l := logger.With().Ctx(ctx).Logger()
	e := l.Info()
	for range n {
		e.Msg("x") // T
		e = outer(e)
		e.Msg("x") // T
		e = phi(e)
		e.Msg("x") // T
		e = rec(e, n)
	}
	e.Msg("x") // T
}`,
}

// TestTraceOrderDoesNotMatter checks that the analyzer is silent on each
// terminator, both alone and with the others, whichever terminator it traces
// first. A merge with `some` on a cycle made the answer depend on what
// the trace of an earlier terminator kept (#408, #441).
func TestTraceOrderDoesNotMatter(t *testing.T) {
	var sources []string
	var terms [][]int // the lines of the terminators of each program
	for _, body := range traceOrderPrograms {
		src := "package p\n\nimport (\n\t\"context\"\n\n\t\"github.com/rs/zerolog\"\n)\n\n" + body + "\n"
		lines := strings.Split(src, "\n")
		var at []int
		for i, l := range lines {
			if strings.HasSuffix(l, "// T") {
				at = append(at, i+1)
			}
		}
		sources = append(sources, src)
		for _, keep := range at {
			alone := make([]string, len(lines))
			for i, l := range lines {
				alone[i] = l
				if i+1 != keep && strings.HasSuffix(l, "// T") {
					recv := strings.SplitN(l, ".Msg(", 2)[0]
					event := strings.TrimLeft(recv, "\t")
					alone[i] = recv[:len(recv)-len(event)] + "_ = " + event
				}
			}
			sources = append(sources, strings.Join(alone, "\n"))
		}
		terms = append(terms, at)
	}

	reported := traceOrderReported(t, sources)
	next := 0
	for p, at := range terms {
		all := reported[next]
		next++
		for _, line := range at {
			if alone := reported[next]; all[line] || alone[line] {
				t.Errorf("program %d: the analyzer reports the terminator on line %d with the others: %v, and alone: %v\n%s",
					p, line, all[line], alone[line], sources[next])
			}
			next++
		}
	}
}

// traceOrderReported runs the analyzer on each source, as a package of its
// own, and returns the lines it reports in each.
func traceOrderReported(t *testing.T, sources []string) []map[int]bool {
	t.Helper()
	dir := t.TempDir()
	if err := os.CopyFS(filepath.Join(dir, "src"), os.DirFS(filepath.Join(analysistest.TestData(), "src"))); err != nil {
		t.Fatal(err)
	}
	names := make([]string, len(sources))
	index := make(map[string]int, len(sources))
	for i, src := range sources {
		names[i] = fmt.Sprintf("order%03d", i)
		index[names[i]] = i
		pkgDir := filepath.Join(dir, "src", names[i])
		if err := os.MkdirAll(pkgDir, 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(pkgDir, "a.go"), []byte(src), 0o600); err != nil {
			t.Fatal(err)
		}
	}
	reported := make([]map[int]bool, len(sources))
	for i := range reported {
		reported[i] = map[int]bool{}
	}
	rec := &traceOrderRecorder{}
	for _, r := range analysistest.Run(rec, dir, zerologlintctx.Analyzer, names...) {
		if r.Err != nil {
			t.Fatalf("the analyzer failed on %s: %v", r.Action.Package.PkgPath, r.Err)
		}
		for _, d := range r.Diagnostics {
			reported[index[r.Action.Package.PkgPath]][r.Pass.Fset.Position(d.Pos).Line] = true
		}
	}
	if len(rec.problems) > 0 {
		t.Fatalf("the analyzer did not run: %s", strings.Join(rec.problems, "\n"))
	}
	return reported
}

// traceOrderRecorder keeps what analysistest reports, but for a finding of
// the analyzer, which has no want comment to match here.
type traceOrderRecorder struct{ problems []string }

func (r *traceOrderRecorder) Errorf(format string, args ...any) {
	if msg := fmt.Sprintf(format, args...); !strings.Contains(msg, "unexpected diagnostic") {
		r.problems = append(r.problems, msg)
	}
}
