//go:build leanmodel || oracle

// The generator of functions with Ctx calls in place, which
// TestCtxInPlaceAgreesWithLean holds to the Lean model, and the oracle
// (oracle_test.go) runs.
//
//declscope:namespace program

package zerologlintctx_test

import (
	"fmt"
	"strings"

	"pgregory.net/rapid"
)

// programInPlaceOrigins are the ways a generated function makes an event: with no
// context, with context in the chain, or from the logger in the context. A
// Logger in a variable would be a variable in memory, which the model of Ctx
// in place has not got, so each starts from a function that returns one.
var programInPlaceOrigins = []string{
	"log.Info()",
	"log.Warn().Ctx(ctx)",
	"zerolog.Ctx(ctx).Info()",
	"log.Info().Str(\"k\", \"v\")",
}

// programInPlaceGen writes the Go source of a function whose events are made once,
// outside loops, held by more than one variable, some of which start nil, and
// given a context in place by Ctx calls whose result is not used, in branches
// and loops, under nil checks, on what Event.Discard returns, on another
// variable that is the same event, and given a fresh context on another
// variable that shares an event, then maybe the context in scope on the same
// variable or another, with returns in branches, and terminators
// deferred where no branch or loop is around them. It draws each choice from
// t, so that rapid shrinks a failing function to a small one: the first of
// each choice is the simplest.
type programInPlaceGen struct {
	t      *rapid.T
	out    strings.Builder
	indent int
	vars   []string
}

func (g *programInPlaceGen) line(format string, args ...any) {
	g.out.WriteString(strings.Repeat("\t", g.indent))
	fmt.Fprintf(&g.out, format, args...)
	g.out.WriteByte('\n')
}

// event is a variable that holds an event, or nil.
func (g *programInPlaceGen) event() string {
	return rapid.SampledFrom(g.vars).Draw(g.t, "event")
}

// origin makes an event.
func (g *programInPlaceGen) origin() string {
	return rapid.SampledFrom(programInPlaceOrigins).Draw(g.t, "origin")
}

func (g *programInPlaceGen) cond() string {
	return fmt.Sprintf("c%d", rapid.IntRange(0, 2).Draw(g.t, "cond"))
}

func (g *programInPlaceGen) block(depth int, inLoop bool) {
	for range rapid.IntRange(1, 3).Draw(g.t, "statements") {
		g.statement(depth, inLoop)
	}
}

// programInPlaceStatements are the kinds of statement, some more than once to draw
// them more often. Those that nest come last, so that rapid shrinks to a flat
// function.
var programInPlaceStatements = []int{0, 0, 1, 1, 2, 3, 4, 5, 6, 6, 10, 11, 12, 13, 14, 15, 9, 7, 7, 8}

func (g *programInPlaceGen) statement(depth int, inLoop bool) {
	kinds := programInPlaceStatements
	if depth >= 3 {
		kinds = kinds[:len(kinds)-3]
	}
	switch rapid.SampledFrom(kinds).Draw(g.t, "statement") {
	case 0:
		g.line("%s.%s", g.event(), rapid.SampledFrom([]string{"Msg(\"m\")", "Send()"}).Draw(g.t, "terminator"))
	case 1:
		g.line("%s.Ctx(ctx)", g.event())
	case 2:
		g.line("%s.Ctx(context.Background())", g.event())
	case 3:
		g.line("%s = %s", g.event(), g.event())
	case 4:
		g.line("%s = %s.Str(\"k\", \"v\")", g.event(), g.event())
	case 5:
		g.line("%s = nil", g.event())
	case 6:
		if inLoop {
			g.line("%s = %s", g.event(), g.event())
			return
		}
		g.line("%s = %s", g.event(), g.origin())
	case 10:
		// A return that skips what comes after it, for a deferred
		// terminator.
		g.line("if %s {", g.cond())
		g.line("\treturn")
		g.line("}")
	case 11:
		// The shape of #446: a Ctx call given a fresh context in a branch
		// that returns, then a Phi of the event and another one given its
		// context in place, and a terminator on the Phi. The fresh call
		// cannot run before the terminator.
		x, v := g.event(), g.event()
		g.line("if %s {", g.cond())
		g.line("\t%s.Ctx(context.Background())", x)
		g.line("\treturn")
		g.line("}")
		g.line("if %s {", g.cond())
		g.line("\t%s.Ctx(ctx)", v)
		g.line("\t%s = %s", x, v)
		g.line("}")
		g.line("%s.Msg(\"m\")", x)
	case 12:
		// The shape of #447: a variable that takes an event in a branch,
		// so that it is a Phi of nil or another value, then a nil check,
		// and a Ctx call under it, or after a return on nil. The check and
		// the call may be on other variables.
		x, v := g.event(), g.event()
		g.line("if %s {", g.cond())
		g.line("\t%s = %s", x, v)
		g.line("}")
		checked := rapid.SampledFrom([]string{x, x, g.event()}).Draw(g.t, "checked")
		recv := rapid.SampledFrom([]string{x, x, g.event()}).Draw(g.t, "receiver")
		if rapid.Bool().Draw(g.t, "return on nil") {
			g.line("if %s == nil {", checked)
			g.line("\treturn")
			g.line("}")
			g.line("%s.Ctx(ctx)", recv)
			return
		}
		g.line("if %s != nil {", checked)
		g.line("\t%s.Ctx(ctx)", recv)
		g.line("\t%s.Msg(\"m\")", g.event())
		g.line("}")
	case 13:
		// The shape of #442: a variable that takes what Event.Discard
		// returns in a branch, so that it is a Phi with a nil edge, then a
		// Ctx call on it. Discard disables the event it runs on, but zerolog still
		// runs its hooks, so that event is not given context. The model
		// takes a call of Discard for an event made where it runs, so in a
		// loop the edge is the nil constant.
		x := g.event()
		g.line("if %s {", g.cond())
		if inLoop {
			g.line("\t%s = nil", x)
		} else {
			g.line("\t%s = %s.Discard()", x, g.event())
		}
		g.line("}")
		g.line("%s.Ctx(ctx)", x)
	case 14:
		// The shape of #448: a variable that takes a value in a branch, so
		// that it is a Phi, then another that is it or a chain of it on
		// each path, or a chain of it while the first takes a chain of
		// itself. A Ctx call on the second, and a terminator on the first.
		// The edge may be another value instead.
		x, y := g.event(), g.event()
		g.line("if %s {", g.cond())
		g.line("	%s = %s", x, g.event())
		g.line("}")
		chain := x + ".Str(\"k\", \"v\")"
		edge := rapid.SampledFrom([]string{chain, chain, g.event()}).Draw(g.t, "edge")
		if rapid.Bool().Draw(g.t, "chain before the join") {
			g.line("%s = %s", y, chain)
			g.line("if %s {", g.cond())
			g.line("\t%s = %s", x, edge)
		} else {
			g.line("%s = %s", y, x)
			g.line("if %s {", g.cond())
			g.line("\t%s = %s", y, edge)
		}
		g.line("}")
		g.line("%s.Ctx(ctx)", y)
		g.line("%s.Msg(\"m\")", x)
	case 15:
		// The shape of #431 and #438: a variable that takes a value in a
		// branch, so that it is a Phi, then another that takes the first
		// in a branch, so that it is a Phi with the first as an edge. A
		// Ctx call given a fresh context on one, and a terminator on the
		// other, before the call or after it. After the fresh call, the
		// shape of #467: a Ctx call given ctx on the same variable, which
		// undoes it, or on another.
		x, y := g.event(), g.event()
		g.line("if %s {", g.cond())
		g.line("\t%s = %s", x, g.event())
		g.line("}")
		g.line("if %s {", g.cond())
		g.line("\t%s = %s", y, x)
		g.line("}")
		fresh, term := x, y
		if rapid.Bool().Draw(g.t, "fresh on the Phi that takes the other") {
			fresh, term = y, x
		}
		if rapid.Bool().Draw(g.t, "terminator first") {
			g.line("%s.Msg(\"m\")", term)
			g.line("%s.Ctx(context.Background())", fresh)
			return
		}
		g.line("%s.Ctx(context.Background())", fresh)
		if rapid.Bool().Draw(g.t, "ctx after the fresh call") {
			g.line("%s.Ctx(ctx)", rapid.SampledFrom([]string{fresh, fresh, g.event()}).Draw(g.t, "ctx receiver"))
		}
		g.line("%s.Msg(\"m\")", term)
	case 9:
		// An event that gets its context in a branch, and another
		// variable that holds it only there, and nil or another event
		// on the other path: the walk must drop that edge.
		g.line("if %s {", g.cond())
		v := g.event()
		g.line("\t%s.Ctx(ctx)", v)
		g.line("\t%s = %s", g.event(), v)
		g.line("}")
	case 7:
		g.line("if %s {", g.cond())
		g.indent++
		g.block(depth+1, inLoop)
		g.indent--
		if rapid.Bool().Draw(g.t, "else") {
			g.line("} else {")
			g.indent++
			g.block(depth+1, inLoop)
			g.indent--
		}
		g.line("}")
	default:
		g.line("for %s {", g.cond())
		g.indent++
		g.block(depth+1, true)
		if rapid.Bool().Draw(g.t, "break") {
			g.line("if %s {", g.cond())
			g.line("\tbreak")
			g.line("}")
		}
		g.indent--
		g.line("}")
	}
}

// inPlaceProgram draws the source of package name.
//
//declscope:shared // the in-place test holds it to the model, and the oracle runs it
func inPlaceProgram(name string) *rapid.Generator[string] {
	return rapid.Custom(func(t *rapid.T) string {
		g := &programInPlaceGen{t: t, indent: 1}
		origins := rapid.IntRange(1, 3).Draw(t, "origins")
		for i := range origins {
			g.line("o%d := %s", i, g.origin())
			g.vars = append(g.vars, fmt.Sprintf("o%d", i))
		}
		for i := range rapid.IntRange(1, 3).Draw(t, "aliases") {
			if rapid.Bool().Draw(t, "nil alias") {
				g.line("var e%d *zerolog.Event", i)
			} else {
				g.line("e%d := o%d", i, rapid.IntRange(0, origins-1).Draw(t, "alias of"))
			}
			g.vars = append(g.vars, fmt.Sprintf("e%d", i))
		}
		for _, v := range g.vars {
			g.line("_ = %s", v)
		}
		for range rapid.IntRange(1, 6).Draw(t, "top statements") {
			// A terminator deferred where every path to a return after it
			// passes it, which is where Prog.silentDeferred reads it as
			// the analyzer does (outsideDeferred).
			if rapid.IntRange(0, 2).Draw(t, "defer") == 2 {
				g.line("defer %s.%s", g.event(), rapid.SampledFrom([]string{"Msg(\"d\")", "Send()"}).Draw(t, "deferred terminator"))
			}
			g.statement(0, false)
		}
		g.line("%s.Msg(\"end\")", g.event())
		var src strings.Builder
		fmt.Fprintf(&src, "package %s\n\nimport (\n\t\"context\"\n\n\t\"github.com/rs/zerolog\"\n\t\"github.com/rs/zerolog/log\"\n)\n\n", name)
		src.WriteString("var _ = context.Background\nvar _ = zerolog.Ctx\nvar _ = log.Info\n\n")
		src.WriteString("func f(ctx context.Context, c0, c1, c2 bool) {\n")
		src.WriteString(g.out.String())
		src.WriteString("}\n")
		return src.String()
	})
}
