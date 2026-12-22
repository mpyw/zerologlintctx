//go:build leanmodel || oracle

//declscope:namespace gen

package zerologlintctx_test

import (
	"fmt"
	"math/rand/v2"
	"strings"
)

// genProgram writes the Go source of package name, which has a function f
// whose events go through branches and loops, and are logged where a
// terminator is called on them.
//
// What it leaves out is what the Lean model does not have: the events are
// local variables that nothing else holds, are never copied by a call, and the
// loggers are each made once, before anything else. A closure may capture an
// event or a logger, and read it. It never writes one: the tracer does not see
// what a closure writes (the known limitation "Stores by a closure"). A Ctx
// call on an event always gives its result back to the event it was called on,
// so that the analyzer's search for an event updated in place (see
// eventIndex.eventCtxSetInPlace) finds what the trace of the chain finds.
//
//declscope:shared // the program tests generate what they hold to the model by it
func genProgram(name string, rng *rand.Rand, opts genOptions) string {
	if opts.closures && (opts.ctxCalls || opts.literals || opts.stores) {
		panic("closures are not combined with the other options")
	}
	g := &progGen{rng: rng, opts: opts}
	g.loggers = 2 + rng.IntN(4)
	g.events = 1 + rng.IntN(3)
	g.conds = 3

	var bodyBuf strings.Builder
	g.out = &bodyBuf
	g.indent = 1
	g.declareLoggers()
	if opts.literals {
		g.line("id := func(e *zerolog.Event) *zerolog.Event { return e }")
		g.line("_ = id")
	}
	if opts.stores {
		g.declareMemory()
	}
	g.declareEvents()
	n := 2 + rng.IntN(5)
	defineAt := -1
	if opts.closures {
		defineAt = rng.IntN(n)
	}
	for i := range n {
		if i == defineAt {
			g.defineClosure()
		}
		g.statement(0, false)
	}
	for _, c := range g.closures {
		if c.called == 0 {
			g.callClosure(c)
		}
		if c.run == genRunBoth && c.called < 2 {
			g.callClosure(c)
		}
	}

	var src strings.Builder
	fmt.Fprintf(&src, "package %s\n\nimport (\n\t\"context\"\n\t\"io\"\n\n\t\"github.com/rs/zerolog\"\n\t\"github.com/rs/zerolog/log\"\n)\n\n", name)
	src.WriteString("var _ = log.Info\nvar _ = context.Background\n\n")
	if opts.escapes || opts.nestedEscape {
		src.WriteString("var sink func()\n\nfunc run(f func()) { sink = f }\n\n")
	}
	params := "ctx context.Context, w io.Writer, c0, c1, c2 bool, n int"
	if opts.stores {
		src.WriteString("type holder struct {\n\ta, b *zerolog.Event\n\tl    zerolog.Logger\n}\n\n")
		params += ", m int, q *holder"
	}
	fmt.Fprintf(&src, "func f(%s) {\n", params)
	src.WriteString(bodyBuf.String())
	src.WriteString("}\n")
	return src.String()
}

// genOptions says which parts of the model a program may use.
//
//declscope:shared // the program tests pick what to generate by it
type genOptions struct {
	// ctxCalls lets an event take a Ctx call. An event is then never
	// another's: Event.Ctx changes the event it is called on, so that a call
	// on one variable would give context to the other, as the analyzer finds
	// (eventIndex.eventCtxSetInPlace), and the model has no heap to say so.
	ctxCalls bool
	// literals lets an event pass through a func literal that returns it.
	literals bool

	stores bool

	closures bool
	// deferred lets a closure be deferred where it is called, at each of its
	// calls. It needs closures.
	deferred bool
	// escapes lets a closure escape where it is called: be started with go,
	// passed to a call, stored, or both called and deferred. It needs
	// closures. A loop body may then make a closure of its own that captures
	// an event declared in the body, and that escapes or is deferred where it
	// is made (see loopClosure).
	escapes bool
	// nested lets the body of a closure make a closure of its own, which reads
	// events that the outer one captures, and call it there (see
	// nestedClosure). It needs closures.
	nested bool
	// nestedDefer lets the body defer a nested closure in place of calling it,
	// and return early after the defer. It needs nested.
	nestedDefer bool
	// nestedEscape lets the body of a closure that is only called pass a
	// nested closure on in place of calling it: start it with go, pass it to
	// a call, or store it. It may run after the body returns (#473). Half of
	// the closures of f are then only called. It needs nested.
	nestedEscape bool
	// discard lets a chain call be Event.Discard, which returns nil.
	discard bool
}

// genRun is how a closure is run where it is called.
type genRun int

const (
	genRunCall genRun = iota
	genRunDefer
	genRunGo
	genRunPass
	genRunStore
	// genRunBoth calls and defers it, in turn.
	genRunBoth
)

type genClosure struct {
	name   string
	called int
	run    genRun
}

type progGen struct {
	rng     *rand.Rand
	opts    genOptions
	out     *strings.Builder
	indent  int
	loggers int
	events  int
	conds   int

	loops []string

	scoped []string
	scopes int

	closures  []*genClosure
	named     int
	inClosure bool
	nesting   bool // writing a closure nested in another
	// outerCalled says that the closure being written is only called, so its
	// body may pass a nested closure on (nestedEscape).
	outerCalled bool
	captured    []string
	locals      []string

	// loopEvents counts the events declared in loop bodies, which are named
	// on from the events of f.
	loopEvents int
}

func (g *progGen) line(format string, args ...any) {
	g.out.WriteString(strings.Repeat("\t", g.indent))
	fmt.Fprintf(g.out, format, args...)
	g.out.WriteByte('\n')
}

func (g *progGen) pick(options ...string) string { return options[g.rng.IntN(len(options))] }

// declareLoggers makes l0, l1, ... each from the one before it or from
// nothing, with a context, with narrowed sources, or with a fresh context.
func (g *progGen) declareLoggers() {
	for i := range g.loggers {
		from := "l0"
		if i > 0 {
			from = fmt.Sprintf("l%d", g.rng.IntN(i))
		}
		g.line("l%d := %s", i, g.loggerRecipe(from, i == 0))
	}
	for i := range g.loggers {
		g.line("_ = l%d", i)
	}
}

func (g *progGen) loggerRecipe(from string, first bool) string {
	if first {
		return g.pick("zerolog.New(w)", "zerolog.Nop()")
	}
	return g.pick(
		"zerolog.New(w)",
		from+".With().Ctx(ctx).Logger()",
		from+".With().Ctx(ctx).Logger()",
		from+".With().Str(\"k\", \"v\").Logger()",
		from+".With().Ctx(ctx).Str(\"k\", \"v\").Logger()",
		from+".Level(zerolog.InfoLevel)",
		from+".Output(w)",
		from+".Output(w)",
		from+".With().Ctx(context.Background()).Logger()",
	)
}

func (g *progGen) declareMemory() {
	g.line("var h holder")
	g.line("p := &h")
	g.line("var arr [3]*zerolog.Event")
	g.line("s := make([]*zerolog.Event, n)")
	g.line("_, _, _, _ = &h, p, &arr, s")
}

func (g *progGen) declareEvents() {
	for i := range g.events {
		g.line("var e%d *zerolog.Event", i)
		g.line("_ = e%d", i)
		if g.rng.IntN(10) > 2 {
			g.line("e%d = %s", i, g.source())
		}
	}
}

// source makes an event.
func (g *progGen) source() string {
	if g.opts.stores && g.rng.IntN(3) == 0 {
		return "zerolog.Ctx(ctx).Info()"
	}
	l := g.logger()
	switch g.rng.IntN(20) {
	case 0, 1, 2:
		return "zerolog.Ctx(ctx).Info()"
	case 3:
		return "log.Info()"
	case 4:
		return "zerolog.Ctx(context.Background()).Info()"
	default:
		return fmt.Sprintf("%s.%s()", l, g.pick("Info", "Warn", "Debug"))
	}
}

func (g *progGen) event() string {
	if g.inClosure {
		pool := append(append([]string{}, g.captured...), g.locals...)
		return pool[g.rng.IntN(len(pool))]
	}
	if g.opts.stores && g.rng.IntN(5) < 3 {
		return g.place()
	}
	return fmt.Sprintf("e%d", g.rng.IntN(g.events))
}

// target is an event to write: in a closure only one of its own, since a
// closure that writes a variable it captures is what the tracer does not
// follow (the known limitation "Stores by a closure").
func (g *progGen) target() string {
	if g.inClosure {
		return g.locals[g.rng.IntN(len(g.locals))]
	}
	return g.event()
}

func (g *progGen) logger() string {
	if g.opts.stores && g.rng.IntN(4) == 0 {
		return g.pick("h.l", "p.l", "q.l")
	}
	return fmt.Sprintf("l%d", g.rng.IntN(g.loggers))
}

func (g *progGen) place() string {
	options := []string{"h.a", "h.b", "p.a", "p.b", "q.a", "q.b", "arr[0]", "arr[1]", "arr[n]", "arr[m]",
		"s[0]", "s[2]", "s[n]", "s[m]"}
	for _, i := range g.loops {
		for range 5 {
			options = append(options, "arr["+i+"]", "s["+i+"]")
		}
	}
	for range 3 {
		options = append(options, g.scoped...)
	}
	return g.pick(options...)
}

func (g *progGen) cond() string { return fmt.Sprintf("c%d", g.rng.IntN(g.conds)) }

// block writes up to n statements, deeper than depth.
func (g *progGen) block(depth int, inLoop bool, n int) {
	for range n {
		g.statement(depth, inLoop)
	}
}

func (g *progGen) statement(depth int, inLoop bool) {
	if g.opts.closures && !g.inClosure {
		if depth == 0 && len(g.closures) < 2 && g.rng.IntN(8) == 0 {
			g.defineClosure()
			return
		}
		if len(g.closures) > 0 && g.rng.IntN(4) == 0 {
			g.callClosure(g.closures[g.rng.IntN(len(g.closures))])
			return
		}
	}
	if g.opts.literals && g.rng.IntN(4) == 0 {
		g.line("%s = id(%s)", g.event(), g.event())
		return
	}
	if g.opts.stores && g.rng.IntN(8) == 0 {
		g.line("%s = %s", g.logger(), g.loggerRecipe(g.logger(), false))
		return
	}
	if g.opts.stores && inLoop && depth < 3 && g.rng.IntN(4) == 0 {
		g.scope(depth)
		return
	}
	if g.opts.stores && g.rng.IntN(6) == 0 {
		place := g.place()
		g.line("%s = %s", place, g.source())
		read := place
		if g.rng.IntN(3) == 0 {
			read = g.place()
		}
		g.line("%s.%s", read, g.pick("Msg(\"m\")", "Send()"))
		return
	}
	switch k := g.rng.IntN(20); {
	case k < 5:
		g.terminator()
	case k < 8:
		g.line("%s = %s", g.target(), g.source())
	case k < 10:
		e := g.target()
		calls := []string{"Str(\"k\", \"v\")", "Int(\"n\", 1)", "Bool(\"b\", true)"}
		if g.opts.discard {
			calls = append(calls, "Discard()")
		}
		g.line("%s = %s.%s", e, g.pickEvent(e), g.pick(calls...))
	case k < 11:
		g.line("%s = nil", g.target())
	case k < 12 && !g.opts.ctxCalls:
		e := g.target()
		g.line("%s = %s", e, g.event())
	case k < 14 && g.opts.ctxCalls:
		e := g.event()
		g.line("%s = %s.Ctx(%s)", e, e, g.pick("ctx", "ctx", "context.Background()"))
	case k < 17 && depth < 3:
		g.line("if %s {", g.cond())
		g.indent++
		g.block(depth+1, inLoop, 1+g.rng.IntN(3))
		g.indent--
		if g.rng.IntN(2) == 0 {
			g.line("} else {")
			g.indent++
			g.block(depth+1, inLoop, 1+g.rng.IntN(3))
			g.indent--
		}
		g.line("}")
	case k < 19 && depth < 3:
		counter := ""
		switch {
		case g.opts.stores && g.rng.IntN(3) != 0:
			counter = fmt.Sprintf("i%d", depth)
			g.line("for %s := range n {", counter)
		case g.rng.IntN(3) == 0:
			g.line("for range n {")
		default:
			g.line("for %s {", g.cond())
		}
		g.indent++
		if counter != "" {
			g.line("_ = %s", counter)
			g.loops = append(g.loops, counter)
		}
		closureAt := -1
		if g.opts.escapes && !g.inClosure && g.loopEvents == 0 && g.rng.IntN(2) == 0 {
			closureAt = g.rng.IntN(2)
		}
		if closureAt == 0 {
			g.loopClosure()
		}
		g.block(depth+1, true, 1+g.rng.IntN(3))
		if closureAt == 1 {
			g.loopClosure()
		}
		if g.rng.IntN(3) == 0 {
			g.line("if %s {", g.cond())
			g.line("\t%s", g.pick("break", "continue"))
			g.line("}")
		}
		g.indent--
		g.line("}")
		if counter != "" {
			g.loops = g.loops[:len(g.loops)-1]
		}
	default:
		g.terminator()
	}
}

func (g *progGen) defineClosure() {
	c := &genClosure{name: g.closureName()}
	switch {
	case g.opts.nestedEscape && g.rng.IntN(2) == 0:
	case g.opts.escapes:
		c.run = genRun(g.rng.IntN(int(genRunBoth) + 1))
	case g.opts.deferred && g.rng.IntN(2) == 0:
		c.run = genRunDefer
	}
	g.closures = append(g.closures, c)
	g.outerCalled = c.run == genRunCall
	defer func() { g.outerCalled = false }()
	var captured []string
	for i := range g.events {
		if g.rng.IntN(2) == 0 {
			captured = append(captured, fmt.Sprintf("e%d", i))
		}
	}
	if len(captured) == 0 {
		captured = []string{fmt.Sprintf("e%d", g.rng.IntN(g.events))}
	}
	g.writeClosure(c.name, captured, "")
}

func (g *progGen) closureName() string {
	name := fmt.Sprintf("g%d", g.named)
	g.named++
	return name
}

// writeClosure writes a closure literal assigned to name, which reads the
// events captured. When last is not empty, the closure ends with a terminator
// on it.
func (g *progGen) writeClosure(name string, captured []string, last string) {
	g.captured = captured
	g.locals = nil
	g.line("%s := func() {", name)
	g.indent++
	g.inClosure = true
	for _, e := range g.captured {
		g.line("_ = %s", e)
	}
	for i := range 1 + g.rng.IntN(2) {
		x := fmt.Sprintf("x%d", i)
		g.line("var %s *zerolog.Event", x)
		g.line("_ = %s", x)
		g.locals = append(g.locals, x)
		if g.rng.IntN(2) == 0 {
			g.line("%s = %s", x, g.source())
		}
	}
	// run is how the body runs the nested closure: a call, a defer, or one of
	// the ways it passes it on.
	nested, run, ran := "", "%s()", false
	if g.opts.nested && !g.nesting && g.rng.IntN(2) == 0 {
		escRun := g.opts.nestedEscape && g.outerCalled && g.rng.IntN(2) == 0
		if escRun && g.rng.IntN(3) == 0 {
			// Made in another block of the body than its entry, and passed on
			// there, where it is in scope.
			g.line("if %s {", g.cond())
			g.indent++
			name := g.nestedClosure()
			g.line(g.pick("go %s()", "run(%s)", "sink = %s"), name)
			g.indent--
			g.line("}")
		} else {
			nested = g.nestedClosure()
			switch {
			case escRun:
				run = g.pick("go %s()", "run(%s)", "sink = %s")
			case g.opts.nestedDefer && g.rng.IntN(2) == 0:
				run = "defer %s()"
			}
			if g.rng.IntN(2) == 0 {
				g.line(run, nested)
				ran = true
			}
		}
	}
	g.block(1, false, 1+g.rng.IntN(4))
	if run != "%s()" && g.rng.IntN(3) == 0 {
		// A return of the body after the first defer, if it ran, that skips
		// the second.
		g.line("if %s {", g.cond())
		g.line("\treturn")
		g.line("}")
	}
	if nested != "" && (!ran || g.rng.IntN(3) == 0) {
		switch g.rng.IntN(3) {
		case 0:
			g.line(run, nested)
		case 1:
			g.line("if %s {", g.cond())
			g.line("\t"+run, nested)
			g.line("}")
		default:
			g.line("for %s {", g.cond())
			g.line("\t"+run, nested)
			g.line("}")
		}
	}
	if last != "" {
		g.line("%s.%s", last, g.pick("Msg(\"m\")", "Send()"))
	}
	g.inClosure = false
	g.indent--
	g.line("}")
}

// nestedClosure writes a closure in the body of the closure being written,
// which reads events that the outer one captures, and returns its name. The
// outer one calls it: in the block that makes it, where a walk from the call
// gets to the entry of the outer body and goes on from where that body runs
// (Guards.nestedRuns), or after a branch or a loop, or in one. With
// nestedDefer, the outer one may defer it there in place of calling it, and
// return early. With nestedEscape, an outer one that is only called may pass
// it on there. It never captures a variable of the outer body, which would be
// one made in a body, and it is only called, only deferred, or only passed on,
// as the model has a nested closure (Prog.innerOk).
func (g *progGen) nestedClosure() string {
	outer, locals := g.captured, g.locals
	var captured []string
	for _, e := range outer {
		if g.rng.IntN(2) == 0 {
			captured = append(captured, e)
		}
	}
	if len(captured) == 0 {
		captured = []string{outer[g.rng.IntN(len(outer))]}
	}
	name := g.closureName()
	g.nesting = true
	g.writeClosure(name, captured, "")
	g.nesting = false
	g.captured, g.locals, g.inClosure = outer, locals, true
	return name
}

// loopClosure declares an event in a loop body, and a closure that captures
// it, and maybe events of f, and that escapes or is deferred: started with go,
// passed to a call, stored, or deferred. Each iteration has an event of its
// own, which the closure made on it reads, with what is stored to it after the
// closure is made, up to where the next iteration makes the event again
// (addStoresAfter). The analyzer reads a deferred one so too, not at the
// returns (walkToRuns, declaredInLoop). The event may be written before the
// closure is made, between where it is made and where it runs, and after
// that. The closure is run only where it is made, since it is out of scope
// after the loop body: it escapes, is deferred, or is both called and deferred,
// which escapes too (Prog.escaping).
func (g *progGen) loopClosure() {
	e := fmt.Sprintf("e%d", g.events+g.loopEvents)
	g.loopEvents++
	g.line("var %s *zerolog.Event", e)
	g.line("_ = %s", e)
	switch g.rng.IntN(4) {
	case 0:
	case 1:
		g.line("%s = %s", e, g.source())
	default:
		// Two writes: the walk forward from the closure of the iteration
		// before meets the second only if it goes past where e is made.
		g.line("%s = %s", e, g.source())
		g.line("%s = %s", e, g.pick("zerolog.Ctx(ctx).Info()", g.source()))
	}
	captured := []string{e}
	for i := range g.events {
		if g.rng.IntN(3) == 0 {
			captured = append(captured, fmt.Sprintf("e%d", i))
		}
	}
	last := ""
	if g.rng.IntN(3) != 0 {
		last = e
	}
	name := g.closureName()
	g.writeClosure(name, captured, last)
	if g.rng.IntN(3) == 0 {
		g.loopEventWrite(e)
	}
	runs := []genRun{genRunGo, genRunPass, genRunStore, genRunDefer, genRunBoth}
	c := &genClosure{name: name, run: runs[g.rng.IntN(len(runs))]}
	g.callClosure(c)
	if c.run == genRunBoth {
		g.callClosure(c)
	}
	if g.rng.IntN(2) == 0 {
		g.loopEventWrite(e)
	}
}

// loopEventWrite writes e, an event declared in a loop body, maybe on a
// branch.
func (g *progGen) loopEventWrite(e string) {
	branch := g.rng.IntN(3) == 0
	if branch {
		g.line("if %s {", g.cond())
		g.indent++
	}
	switch g.rng.IntN(4) {
	case 0:
		g.line("%s = nil", e)
	case 1:
		g.line("%s = %s.%s", e, e, g.pick("Str(\"k\", \"v\")", "Int(\"n\", 1)"))
	default:
		g.line("%s = %s", e, g.source())
	}
	if branch {
		g.indent--
		g.line("}")
	}
}

func (g *progGen) callClosure(c *genClosure) {
	c.called++
	switch c.run {
	case genRunDefer:
		g.line("defer %s()", c.name)
	case genRunGo:
		g.line("go %s()", c.name)
	case genRunPass:
		g.line("run(%s)", c.name)
	case genRunStore:
		g.line("sink = %s", c.name)
	case genRunBoth:
		if c.called%2 == 0 {
			g.line("defer %s()", c.name)
		} else {
			g.line("%s()", c.name)
		}
	default:
		g.line("%s()", c.name)
	}
}

func (g *progGen) scope(depth int) {
	name := fmt.Sprintf("k%d", g.scopes)
	g.scopes++
	g.line("{")
	g.indent++
	g.line("var %s holder", name)
	g.line("_ = &%s", name)
	g.scoped = append(g.scoped, name+".a", name+".b")
	g.block(depth+1, true, 2+g.rng.IntN(4))
	g.scoped = g.scoped[:len(g.scoped)-2]
	g.indent--
	g.line("}")
}

func (g *progGen) terminator() {
	g.line("%s.%s", g.event(), g.pick("Msg(\"m\")", "Send()"))
}

// pickEvent is an event to chain on to: the event it is for, or another.
func (g *progGen) pickEvent(own string) string {
	if !g.opts.ctxCalls && g.rng.IntN(3) == 0 {
		return g.event()
	}
	return own
}
