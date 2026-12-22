//go:build leanmodel

// The closure shapes of a program, counted for the floors of
// TestProgramAgreesWithLean, so the file joins lean_program_test.go's
// namespace.
//
//declscope:namespace program

package zerologlintctx_test

import (
	"regexp"
	"strings"
)

var (
	programClosureStart = regexp.MustCompile(`^(\t+)(g\d+) := func\(\) \{$`)
	programClosureCall  = regexp.MustCompile(`^\t+(g\d+)\(\)$`)
	programClosureDefer = regexp.MustCompile(`^\t+defer (g\d+)\(\)$`)
	programClosureGo    = regexp.MustCompile(`^\t+go (g\d+)\(\)$`)
	programClosurePass  = regexp.MustCompile(`^\t+run\((g\d+)\)$`)
	programClosureStore = regexp.MustCompile(`^\t+sink = (g\d+)$`)
	programCapturedRead = regexp.MustCompile(`^(\t+)_ = (e\d+)$`)
	// An event declared deeper than the body of f is declared in a loop body,
	// where genProgram declares one for a closure that escapes or is deferred
	// (loopClosure).
	programLoopEvent  = regexp.MustCompile(`^\t\t+var (e\d+) \*zerolog\.Event$`)
	programEventWrite = regexp.MustCompile(`^\t+(e\d+) = `)
	programLoggerRead = regexp.MustCompile(`\bl\d+\.(Info|Warn|Debug)\(\)`)
)

type programClosureBody struct {
	name               string
	firstLine, endLine int
	captured           map[string]bool
}

// capturesLoopEvent reports whether the closure captures an event of
// loopEvents.
func (c programClosureBody) capturesLoopEvent(loopEvents map[string]bool) bool {
	for e := range c.captured {
		if loopEvents[e] {
			return true
		}
	}
	return false
}

func programClosuresOf(lines []string) []programClosureBody {
	var out []programClosureBody
	for i, l := range lines {
		m := programClosureStart.FindStringSubmatch(l)
		if m == nil {
			continue
		}
		indent := m[1]
		c := programClosureBody{name: m[2], firstLine: i + 1, captured: map[string]bool{}}
		for j := i + 1; j < len(lines); j++ {
			if lines[j] == indent+"}" {
				c.endLine = j
				break
			}
			if r := programCapturedRead.FindStringSubmatch(lines[j]); r != nil && r[1] == indent+"\t" {
				c.captured[r[2]] = true
			}
		}
		out = append(out, c)
	}
	return out
}

func programClosureShapes(shapes map[string]int, res *programResult) {
	ir := res.ir
	has := map[string]bool{}
	targets := map[int]int{}
	deferTargets := map[int]int{}
	made := 0
	for _, op := range ir.Ops {
		switch op.Op {
		case "mkClosure":
			made++
		case "callFn":
			targets[op.ClosureEntry]++
		case "deferFn":
			deferTargets[op.ClosureEntry]++
		}
	}
	if made == 0 {
		return
	}
	if len(targets) > 0 {
		has["closure called"] = true
	}
	if len(deferTargets) > 0 {
		has["closure deferred"] = true
	}
	if len(targets) > 0 && len(deferTargets) > 0 {
		has["closure called and closure deferred"] = true
	}
	for _, n := range deferTargets {
		if n >= 2 {
			has["closure deferred twice"] = true
		}
	}
	if made >= 2 {
		has["two closures"] = true
	}
	for _, n := range targets {
		if n >= 2 {
			has["closure called twice"] = true
		}
	}
	onCycle := func(b int) bool {
		return programReaches(b, b, func(x int) []int { return ir.Blocks[x].Succs })
	}
	for b, blk := range ir.Blocks {
		for _, x := range blk.Instrs {
			if ir.Ops[x].Op == "callFn" && onCycle(b) {
				has["closure call in a loop"] = true
			}
			if ir.Ops[x].Op == "deferFn" && onCycle(b) {
				has["closure deferred in a loop"] = true
			}
			if ir.Ops[x].Op == "deferFn" && programReturnsSkipping(ir, b) {
				has["return on a path that skips a defer"] = true
			}
		}
		if blk.InClosure && len(blk.Succs) >= 2 {
			has["closure with a branch"] = true
		}
		if blk.InClosure && onCycle(b) {
			has["closure with a loop"] = true
		}
		if blk.InClosure {
			for _, x := range blk.Instrs {
				if ir.Ops[x].Op == "load" {
					has["closure reads a captured variable"] = true
				}
			}
		}
	}
	programNestedShapes(has, ir, onCycle)

	lines := strings.Split(res.source, "\n")
	bodies := programClosuresOf(lines)
	// inBody is the innermost body that has the line.
	inBody := func(line int) *programClosureBody {
		var in *programClosureBody
		for i := range bodies {
			if line >= bodies[i].firstLine && line < bodies[i].endLine {
				in = &bodies[i]
			}
		}
		return in
	}
	// outerOf is the body that a nested body is in.
	outerOf := func(c *programClosureBody) *programClosureBody {
		var in *programClosureBody
		for i := range bodies {
			if bodies[i].firstLine != c.firstLine && c.firstLine >= bodies[i].firstLine && c.firstLine < bodies[i].endLine {
				in = &bodies[i]
			}
		}
		return in
	}
	callsOf := map[string][]int{}
	defersOf := map[string][]int{}
	escapes := map[string]bool{}
	loopEvents := map[string]bool{}
	for i, l := range lines {
		if m := programLoopEvent.FindStringSubmatch(l); m != nil {
			loopEvents[m[1]] = true
		}
		if m := programClosureCall.FindStringSubmatch(l); m != nil {
			callsOf[m[1]] = append(callsOf[m[1]], i)
		}
		if m := programClosureDefer.FindStringSubmatch(l); m != nil {
			defersOf[m[1]] = append(defersOf[m[1]], i)
		}
		for shape, re := range map[string]*regexp.Regexp{
			"closure started with go": programClosureGo, "closure passed to a call": programClosurePass,
			"closure stored": programClosureStore,
		} {
			if m := re.FindStringSubmatch(l); m != nil {
				escapes[m[1]] = true
				has[shape] = true
			}
		}
	}
	for name := range callsOf {
		if len(defersOf[name]) > 0 {
			escapes[name] = true
			has["closure called and deferred"] = true
		}
	}
	for _, c := range bodies {
		if escapes[c.name] && c.capturesLoopEvent(loopEvents) {
			has["closure that escapes captures a variable declared in a loop"] = true
			if programWritesBefore(lines, c, loopEvents) >= 2 {
				has["captured loop variable written twice before a closure that escapes is made"] = true
			}
		}
		if !escapes[c.name] && len(defersOf[c.name]) > 0 && c.capturesLoopEvent(loopEvents) {
			has["deferred closure captures a variable declared in a loop"] = true
		}
		if len(callsOf[c.name]) > 0 && len(defersOf[c.name]) > 0 && c.capturesLoopEvent(loopEvents) {
			has["closure both called and deferred captures a variable declared in a loop"] = true
		}
		if o := outerOf(&c); o != nil {
			switch {
			case escapes[o.name]:
				has["nested closure in a closure that escapes"] = true
			case len(defersOf[o.name]) > 0:
				has["nested closure in a deferred closure"] = true
			default:
				has["nested closure in a closure that is called"] = true
			}
			if len(defersOf[c.name]) > 0 {
				switch {
				case escapes[o.name]:
					has["nested deferred closure in a closure that escapes"] = true
				case len(defersOf[o.name]) > 0:
					has["nested deferred closure in a deferred closure"] = true
				default:
					has["nested deferred closure in a closure that is called"] = true
				}
			}
			if o.capturesLoopEvent(loopEvents) && c.capturesLoopEvent(loopEvents) {
				has["nested closure reads a variable declared in a loop"] = true
			}
			if escapes[c.name] {
				programNestedEscapeShapes(has, lines, c, *o, callsOf[o.name], inBody)
			}
		}
		for i := c.firstLine; i < c.endLine; i++ {
			if programLoggerRead.MatchString(lines[i]) {
				has["closure reads a captured logger"] = true
			}
		}
		for i := c.endLine + 1; i < len(lines); i++ {
			m := programEventWrite.FindStringSubmatch(lines[i])
			if m == nil || !c.captured[m[1]] || inBody(i) != nil {
				continue
			}
			has["captured event written after the closure is made"] = true
			if escapes[c.name] {
				has["captured event written after a closure that escapes is made"] = true
				if loopEvents[m[1]] {
					has["captured loop variable written after a closure that escapes is made"] = true
				}
			}
			if loopEvents[m[1]] && !escapes[c.name] && len(defersOf[c.name]) > 0 {
				has["captured loop variable written after a deferred closure is made"] = true
			}
			if defers := defersOf[c.name]; len(defers) > 0 && i > defers[0] {
				has["captured event written after a defer"] = true
			}
			calls := callsOf[c.name]
			if len(calls) >= 2 && i > calls[0] && i < calls[len(calls)-1] {
				has["captured event written between two calls"] = true
			}
		}
	}
	for i, line := range ir.TermLines {
		v := res.verdicts[i]
		text := strings.TrimSpace(lines[line-1])
		if b := inBody(line - 1); b != nil {
			shapes["terminator in a closure"]++
			shapes["terminator in a closure, "+v]++
			event, _, _ := strings.Cut(text, ".")
			if len(defersOf[b.name]) > 0 {
				shapes["terminator in a deferred closure, "+v]++
				if !escapes[b.name] && loopEvents[event] {
					shapes["terminator on a captured loop variable in a deferred closure, "+v]++
				}
			}
			if escapes[b.name] {
				shapes["terminator in a closure that escapes, "+v]++
				if loopEvents[event] {
					shapes["terminator on a captured loop variable in a closure that escapes, "+v]++
				}
			}
			if strings.HasPrefix(text, "e") {
				shapes["terminator on a captured event in a closure, "+v]++
			}
			if o := outerOf(b); o != nil && b.captured[event] {
				shapes["terminator on a captured event in a nested closure, "+v]++
				if len(defersOf[b.name]) > 0 {
					shapes["terminator on a captured event in a nested deferred closure, "+v]++
				}
				if escapes[o.name] || len(defersOf[o.name]) > 0 {
					shapes["terminator on a captured event in a nested closure in one that escapes or is deferred, "+v]++
				}
				if escapes[b.name] {
					shapes["terminator on a captured event in a nested closure that escapes, "+v]++
				}
			}
			continue
		}
		event, _, _ := strings.Cut(text, ".")
		for _, b := range bodies {
			if b.captured[event] {
				shapes["terminator on an event that a closure captures, "+v]++
				break
			}
		}
	}
	for name := range has {
		shapes[name]++
	}
}

// programNestedEscapeShapes adds the shapes of c, a closure nested in o that
// escapes: how o passes it on, whether o is called twice, and whether an event
// that c captures is written after a call of o, which c may run after (#473).
func programNestedEscapeShapes(
	has map[string]bool,
	lines []string,
	c, o programClosureBody,
	calls []int,
	inBody func(int) *programClosureBody,
) {
	has["nested closure that escapes"] = true
	for i := o.firstLine; i < o.endLine; i++ {
		for shape, re := range map[string]*regexp.Regexp{
			"nested closure started with go": programClosureGo, "nested closure passed to a call": programClosurePass,
			"nested closure stored": programClosureStore,
		} {
			if m := re.FindStringSubmatch(lines[i]); m != nil && m[1] == c.name {
				has[shape] = true
			}
		}
	}
	if len(calls) >= 2 {
		has["body that passes a nested closure on called twice"] = true
	}
	if len(calls) == 0 {
		return
	}
	for i := calls[0] + 1; i < len(lines); i++ {
		if m := programEventWrite.FindStringSubmatch(lines[i]); m != nil && c.captured[m[1]] && inBody(i) == nil {
			has["captured event written after a call of a body that passes a nested closure on"] = true
			return
		}
	}
}

// programWritesBefore counts the writes of an event of loopEvents that c
// captures, from where the event is declared up to the closure.
func programWritesBefore(lines []string, c programClosureBody, loopEvents map[string]bool) int {
	writes := 0
	for i := c.firstLine - 2; i >= 0; i-- {
		if m := programLoopEvent.FindStringSubmatch(lines[i]); m != nil && c.captured[m[1]] {
			return writes
		}
		if m := programEventWrite.FindStringSubmatch(lines[i]); m != nil && loopEvents[m[1]] && c.captured[m[1]] {
			writes++
		}
	}
	return writes
}

// programReturnsSkipping reports whether a return of the function is reached
// from its entry on a path that does not pass the block d.
func programReturnsSkipping(ir *exportedProgram, d int) bool {
	if d == 0 {
		return false
	}
	seen := map[int]bool{0: true}
	stack := []int{0}
	for len(stack) > 0 {
		b := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		blk := ir.Blocks[b]
		if len(blk.Succs) == 0 && !blk.InClosure && len(blk.Preds) > 0 {
			return true
		}
		for _, s := range blk.Succs {
			if s != d && !seen[s] {
				seen[s] = true
				stack = append(stack, s)
			}
		}
	}
	return false
}

// programNestedShapes adds the shapes of the closures nested in a body: made
// there, and called or deferred there, in the entry block of the body, in
// another block of it, in a loop, or twice; and the returns of a body that
// defers one.
func programNestedShapes(has map[string]bool, ir *exportedProgram, onCycle func(int) bool) {
	nestedCalls := map[int]int{}
	nestedDefers := map[int]int{}
	deferBlocks := map[int]bool{}
	for b, blk := range ir.Blocks {
		if !blk.InClosure {
			continue
		}
		where := "another block of the body"
		if len(blk.Preds) == 0 {
			where = "the entry of the body"
		}
		for _, x := range blk.Instrs {
			switch op := ir.Ops[x]; op.Op {
			case "mkClosure":
				has["nested closure"] = true
				has["nested closure made in "+where] = true
			case "callFn":
				nestedCalls[op.ClosureEntry]++
				has["nested closure called in "+where+" that calls it"] = true
				if onCycle(b) {
					has["nested closure call in a loop"] = true
				}
			case "deferFn":
				nestedDefers[op.ClosureEntry]++
				deferBlocks[b] = true
				has["nested closure deferred"] = true
				has["nested closure deferred in "+where] = true
				if onCycle(b) {
					has["nested closure deferred in a loop"] = true
				}
			}
		}
	}
	for _, n := range nestedCalls {
		if n >= 2 {
			has["nested closure called twice"] = true
		}
	}
	for _, n := range nestedDefers {
		if n >= 2 {
			has["nested closure deferred twice"] = true
		}
	}
	for entry, blk := range ir.Blocks {
		if !blk.InClosure || len(blk.Preds) > 0 {
			continue
		}
		body := programBlocksFrom(ir, entry, nil)
		defers, returns := false, 0
		for b := range body {
			defers = defers || deferBlocks[b]
			if len(ir.Blocks[b].Succs) == 0 {
				returns++
			}
		}
		if !defers {
			continue
		}
		if returns >= 2 {
			has["body that defers a nested closure returns twice"] = true
		}
		for b := range programBlocksFrom(ir, entry, deferBlocks) {
			if len(ir.Blocks[b].Succs) == 0 {
				has["body that defers a nested closure returns on a path that skips the defer"] = true
			}
		}
	}
}

// programBlocksFrom returns the blocks that entry leads to, entry included,
// on paths that enter none of stop.
func programBlocksFrom(ir *exportedProgram, entry int, stop map[int]bool) map[int]bool {
	seen := map[int]bool{}
	if stop[entry] {
		return seen
	}
	seen[entry] = true
	stack := []int{entry}
	for len(stack) > 0 {
		b := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		for _, s := range ir.Blocks[b].Succs {
			if !seen[s] && !stop[s] {
				seen[s] = true
				stack = append(stack, s)
			}
		}
	}
	return seen
}
