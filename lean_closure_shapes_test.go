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
	programClosureStart = regexp.MustCompile(`^\t(g\d+) := func\(\) \{$`)
	programClosureCall  = regexp.MustCompile(`^\t+(g\d+)\(\)$`)
	programCapturedRead = regexp.MustCompile(`^\t\t_ = (e\d+)$`)
	programEventWrite   = regexp.MustCompile(`^\t+(e\d+) = `)
	programLoggerRead   = regexp.MustCompile(`\bl\d+\.(Info|Warn|Debug)\(\)`)
)

type programClosureBody struct {
	name               string
	firstLine, endLine int
	captured           map[string]bool
}

func programClosuresOf(lines []string) []programClosureBody {
	var out []programClosureBody
	for i, l := range lines {
		m := programClosureStart.FindStringSubmatch(l)
		if m == nil {
			continue
		}
		c := programClosureBody{name: m[1], firstLine: i + 1, captured: map[string]bool{}}
		for j := i + 1; j < len(lines); j++ {
			if lines[j] == "\t}" {
				c.endLine = j
				break
			}
			if r := programCapturedRead.FindStringSubmatch(lines[j]); r != nil {
				c.captured[r[1]] = true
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
	made := 0
	for _, op := range ir.Ops {
		switch op.Op {
		case "mkClosure":
			made++
		case "callFn":
			targets[op.ClosureEntry]++
		}
	}
	if made == 0 {
		return
	}
	has["closure called"] = true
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

	lines := strings.Split(res.source, "\n")
	bodies := programClosuresOf(lines)
	inBody := func(line int) *programClosureBody {
		for i := range bodies {
			if line >= bodies[i].firstLine && line < bodies[i].endLine {
				return &bodies[i]
			}
		}
		return nil
	}
	callsOf := map[string][]int{}
	for i, l := range lines {
		if m := programClosureCall.FindStringSubmatch(l); m != nil {
			callsOf[m[1]] = append(callsOf[m[1]], i)
		}
	}
	for _, c := range bodies {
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
			calls := callsOf[c.name]
			if len(calls) >= 2 && i > calls[0] && i < calls[len(calls)-1] {
				has["captured event written between two calls"] = true
			}
		}
	}
	for i, line := range ir.TermLines {
		v := res.verdicts[i]
		text := strings.TrimSpace(lines[line-1])
		if inBody(line-1) != nil {
			shapes["terminator in a closure"]++
			shapes["terminator in a closure, "+v]++
			if strings.HasPrefix(text, "e") {
				shapes["terminator on a captured event in a closure, "+v]++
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
