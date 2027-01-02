//go:build oracle

// The programs that the issues about Ctx in place found, each small enough to
// read, run on zerolog and given to the analyzer.
//
//declscope:namespace oracle

package zerologlintctx_test

import (
	"fmt"
	"os"
	"strings"
	"testing"
)

// oracleIssue is a program with one terminator, the line that ends with .Msg.
type oracleIssue struct {
	name string
	// lost tells that a run logs an event without the context, and that the
	// analyzer must report it. Otherwise every run that logs has the context,
	// and the analyzer must be silent.
	lost bool
	body string
}

// oracleTwoPhis makes f and e, two Phis that share an event when f takes e, or
// e takes f, in a branch.
const (
	oracleTwoPhis = `	f := log.Info().Ctx(ctx)
	if c0 {
		f = log.Warn().Ctx(ctx)
	}
	e := log.Error().Ctx(ctx)
	if c1 {
		e = f
	}
`
	oracleTwoPhisTaken = `	e := log.Info().Ctx(ctx)
	if c0 {
		e = log.Warn().Ctx(ctx)
	}
	f := log.Error().Ctx(ctx)
	if c1 {
		f = e
	}
`
	// oraclePhiOfTwo is p, a Phi of two events with no context.
	oraclePhiOfTwo = `	p := log.Info()
	if c0 {
		p = log.Warn()
	}
`
)

var oracleIssues = []oracleIssue{
	{"#416: a Ctx call on a Phi of the event and nil", true, `	o := log.Info()
	var e *zerolog.Event
	if c0 {
		e = o
	}
	e.Ctx(ctx)
	o.Msg("x")
`},
	{"#416: a Ctx call on another Phi of the same two events", true, `	a, b := log.Info(), log.Warn()
	e := a
	if c0 {
		e = b
	}
	e.Ctx(ctx)
	f := a
	if c1 {
		f = b
	}
	f.Msg("x")
`},
	{"#416: a fresh Ctx call on a Phi of two events", true, `	o := log.Info()
	e := o
	if c0 {
		e = log.Warn()
	}
	o.Ctx(ctx)
	e.Ctx(context.Background())
	o.Msg("x")
`},
	{"#414: a fresh Ctx call before an edge with context of its own", true, `	o := log.Info()
	h := o
	if c0 {
		h = o.Ctx(ctx)
		h.Ctx(context.Background())
	} else {
		o.Ctx(ctx)
	}
	h.Msg("x")
`},
	{"#446: a fresh Ctx call after the terminator", false, `	e := zerolog.Ctx(ctx).Info()
	w := log.Warn()
	r := e
	if c0 {
		w.Ctx(ctx)
		r = w
	}
	r.Msg("x")
	e.Ctx(context.Background())
`},
	{"#447: a Ctx call under a nil check", false, `	o := log.Info()
	var e *zerolog.Event
	if c0 {
		e = o
	}
	if e != nil {
		e.Ctx(ctx)
		o.Msg("x")
	}
`},
	{"#447: the same, under another condition", true, `	o := log.Info()
	var e *zerolog.Event
	if c0 {
		e = o
	}
	if c1 {
		e.Ctx(ctx)
		o.Msg("x")
	}
`},
	{"#447: a Ctx call past a nil check", true, `	o := log.Info()
	var e *zerolog.Event
	if c0 {
		e = o
	}
	if e != nil {
		e.Str("k", "v")
	}
	e.Ctx(ctx)
	o.Msg("x")
`},
	{"#423: a Phi edge of the iteration before", true, `	o := log.Info()
	e := o
	for c0 {
		var g *zerolog.Event
		if c1 {
			o.Ctx(ctx)
			g = e
		}
		e.Msg("x")
		e = g
	}
`},
	{"#431: a fresh Ctx call on an edge of the Phi", true, oracleTwoPhis + `	f.Ctx(context.Background())
	e.Msg("x")
`},
	{"#438: a fresh Ctx call on a Phi that takes the Phi", true, oracleTwoPhisTaken + `	f.Ctx(context.Background())
	e.Msg("x")
`},
	{"#431: the fresh Ctx call after the terminator", false, oracleTwoPhis + `	e.Msg("x")
	f.Ctx(context.Background())
`},
	{"#467: a Ctx call undoes the fresh one", false, oracleTwoPhis + `	f.Ctx(context.Background())
	f.Ctx(ctx)
	e.Msg("x")
`},
	{"#467: the two calls the other way", true, oracleTwoPhis + `	f.Ctx(ctx)
	f.Ctx(context.Background())
	e.Msg("x")
`},
	{"#467: a Ctx call on another event leaves the fresh one", true, oracleTwoPhis + `	g := log.Debug()
	f.Ctx(context.Background())
	g.Ctx(ctx)
	e.Msg("x")
`},
	{"#442: a Ctx call on what Discard returns", true, `	e := log.Info()
	d := e
	if c0 {
		d = e.Discard()
	}
	d.Ctx(ctx)
	e.Msg("x")
`},
	{"#448: a Ctx call on another Phi of the same event", false, oraclePhiOfTwo + `	q := p
	if c1 {
		q = p.Str("k", "v")
	}
	q.Ctx(ctx)
	p.Msg("x")
`},
	{"#448: the same, with another event on an edge", true, oraclePhiOfTwo + `	q := p
	if c1 {
		q = log.Debug()
	}
	q.Ctx(ctx)
	p.Msg("x")
`},
	{"#448: a Ctx call on a chain from before the join", false, oraclePhiOfTwo + `	q := p.Str("k", "v")
	if c1 {
		p = p.Str("n", "1")
	}
	q.Ctx(ctx)
	p.Msg("x")
`},
	{"#431: deferred, before the fresh Ctx call", true, oracleTwoPhis + `	defer e.Msg("x")
	f.Ctx(context.Background())
`},
	{"#438: deferred, before the Phi that takes it", true, `	e := log.Info().Ctx(ctx)
	if c0 {
		e = log.Warn().Ctx(ctx)
	}
	defer e.Msg("x")
	f := log.Error().Ctx(ctx)
	if c1 {
		f = e
	}
	f.Ctx(context.Background())
`},
	{"#467: deferred, before both calls", false, oracleTwoPhis + `	defer e.Msg("x")
	f.Ctx(context.Background())
	f.Ctx(ctx)
`},
}

// TestIssuesOnOracle runs each program of oracleIssues on zerolog, and holds both
// zerolog and the analyzer to what its issue says. Its name does not start with
// TestOracle, so that -run TestOracle/<shape> does not run it too.
func TestIssuesOnOracle(t *testing.T) {
	if os.Getenv("ZLC_ORACLE_PROGRAMS") != "" {
		t.Skip("ZLC_ORACLE_PROGRAMS is for generated programs")
	}
	dir := t.TempDir()
	sources := oracleWriteModule(t, dir, oracleShape{
		programs: len(oracleIssues),
		source: func(i int, pkg string) string {
			return fmt.Sprintf("package %s\n\nimport (\n\t\"context\"\n\n\t\"github.com/rs/zerolog\"\n\t\"github.com/rs/zerolog/log\"\n)\n\n"+
				"var _ *zerolog.Event\n\nfunc f(ctx context.Context, c0, c1, c2 bool) {\n%s}\n", pkg, oracleIssues[i].body)
		},
	})
	reported := oracleAnalyze(t, dir)
	sites := oracleRun(t, dir)
	for i, issue := range oracleIssues {
		pkg := fmt.Sprintf("p%04d", i)
		terms := oracleSiteMsg.FindAllStringSubmatch(sources[pkg], -1)
		if len(terms) != 1 {
			t.Fatalf("%s: %d terminators, want 1\n%s", issue.name, len(terms), oracleNumbered(sources[pkg]))
		}
		s := sites[terms[0][1]]
		if got := s.Without > 0; got != issue.lost || s.With+s.Without == 0 || s.Panic > 0 {
			t.Errorf("%s: zerolog logs with the context %d times, without it %d times and %d times in a panic, want without it: %v\n%s",
				issue.name, s.With, s.Without, s.Panic, issue.lost, oracleNumbered(sources[pkg]))
		}
		if got := reported[terms[0][1]]; got != issue.lost {
			t.Errorf("%s: the analyzer reports it: %v, want %v\n%s",
				issue.name, got, issue.lost, oracleNumbered(strings.TrimSuffix(sources[pkg], "\n")))
		}
	}
}
