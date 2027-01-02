//go:build leanmodel || oracle

// The generated half of trace_order_test.go: TestTraceOrderDoesNotMatter has
// programs written by hand.
//
//declscope:namespace traceOrder

package zerologlintctx_test

import (
	"math/rand/v2"
	"regexp"
	"strings"
	"testing"
)

// traceOrderTerminator is a line with a terminator of genProgram: what is
// before the receiver, a defer included, and the receiver.
var traceOrderTerminator = regexp.MustCompile(`^(\t+)(?:defer )?(\S.*)\.(?:Msg\("[^"]*"\)|Send\(\))$`)

// TestTraceOrderOfGeneratedPrograms holds the answer for each terminator of a
// generated program to the answer when it is the only one: what the tracer
// kept for the terminators before it must not change it. Two shapes mix
// parts that the Lean model does not have together, so no proof says it of them.
// No program gets to the two merges that go through or (verdict.or), so whether
// a loop can close a cycle through one stays open (proof/INVARIANTS.md).
// Each program has a loop and two terminators, since the answer can depend on
// the order only through a cycle. Each floor is about three quarters of what
// the programs have.
func TestTraceOrderOfGeneratedPrograms(t *testing.T) {
	const programs = 250
	for _, shape := range []struct {
		name   string
		seed   uint64
		opts   genOptions
		floors map[string]int
	}{
		{"plain", 61, genOptions{}, map[string]int{"terminators": 1526, "reported": 969, "silent": 557}},
		{"func literals", 79, genOptions{literals: true}, map[string]int{"terminators": 908, "reported": 600, "silent": 307}},
		{"mixed", 71, genOptions{ctxCalls: true, literals: true, stores: true, discard: true}, map[string]int{"terminators": 727, "reported": 481, "silent": 246}},
		{"mixed closures", 73, genOptions{closures: true, deferred: true, escapes: true, discard: true}, map[string]int{"terminators": 2058, "reported": 1335, "silent": 722}},
	} {
		t.Run(shape.name, func(t *testing.T) {
			rng := rand.New(rand.NewPCG(shape.seed, 11))
			var sources []string
			var terms [][]int // the lines of the terminators of each program
			for len(terms) < programs {
				src := genProgram("p", rng, shape.opts)
				lines := strings.Split(src, "\n")
				var at []int
				for i, l := range lines {
					if traceOrderTerminator.MatchString(l) {
						at = append(at, i)
					}
				}
				if len(at) < 2 || !strings.Contains(src, "\tfor ") {
					continue
				}
				terms = append(terms, at)
				sources = append(sources, src)
				for _, keep := range at {
					alone := append([]string(nil), lines...)
					for _, i := range at {
						if i != keep {
							alone[i] = traceOrderTerminator.ReplaceAllString(lines[i], "${1}_ = $2")
						}
					}
					sources = append(sources, strings.Join(alone, "\n"))
				}
			}

			reported := traceOrderReported(t, sources)
			counts := map[string]int{}
			next := 0
			for p, at := range terms {
				all, whole := reported[next], sources[next]
				next++
				for _, i := range at {
					line := i + 1
					with, alone := all[line], reported[next][line]
					next++
					counts["terminators"]++
					if with {
						counts["reported"]++
					} else {
						counts["silent"]++
					}
					if with != alone {
						t.Errorf("program %d: the analyzer reports the terminator on line %d with the others: %v, and alone: %v\n%s",
							p, line, with, alone, whole)
					}
				}
			}
			t.Logf("counts: %v", counts)
			for name, floor := range shape.floors {
				if counts[name] < floor {
					t.Errorf("%s: %d, below its floor of %d", name, counts[name], floor)
				}
			}
		})
	}
}
