// Package abstract is the forward abstract interpretation of
// docs/REDESIGN.md (#454), behind the analyzer's -abstract flag. It
// imports zerologapi for what a zerolog call does, and nothing of
// internal/chain or internal/ssaflow. The files in pipeline order,
// each with the section of docs/REDESIGN.md it implements:
//
//   - check.go: the entry point and the verdict at a terminator
//     ("The verdict at a terminator").
//   - fixpoint.go: the iteration over blocks and functions, its
//     rounds and caps ("Join, loops, and termination").
//   - fixpoint_facts.go: the cross-function facts the iteration
//     reads and writes — call edges, escapes, globals
//     ("Calls the analysis cannot see").
//   - fixpoint_summary.go: summary construction from a function's
//     last analysis ("Closures and func literals").
//   - transfer_block.go: the transfer of blocks, branches and
//     values ("Path conditions").
//   - transfer_memory.go: loads, stores and places
//     ("Abstract values and cells").
//   - transfer_call.go: calls, known and unseen
//     ("Calls the analysis cannot see").
//   - transfer_zerolog.go: the zerolog chain transfer
//     ("Context state").
//   - summary.go: applying a summary at a call
//     ("Closures and func literals").
//   - nil.go: nil checks on SSA values ("Path conditions").
//
// The domain subpackage is the lattice itself, one file per
// concept of "The domain": prov.go (provenance), value.go
// (abstract values), object.go (abstract objects and cells),
// state.go (the state and its join), must.go (must-write
// facts), weak.go (the weak-write layer) and unknown.go (type
// relevance and unknown values).
package abstract

import (
	"cmp"
	"fmt"
	"go/token"
	"go/types"
	"os"
	"sort"
	"strconv"
	"strings"
	"time"

	"golang.org/x/tools/go/analysis/passes/buildssa"
	"golang.org/x/tools/go/ssa"

	"github.com/mpyw/zerologlintctx/internal/abstract/domain"
	"github.com/mpyw/zerologlintctx/internal/zerologapi"
)

// The messages of the two findings, as the current checker gives
// them. Each takes the context name.
const (
	checkMissingCtx    = "zerolog call chain missing .Ctx(%s)"
	checkDirectLogging = "zerolog direct logging bypasses context; use Event chain with .Ctx(%s)"
)

// checkFinding is the verdict at one call: whether it is reported, and
// whether it is direct logging.
//
//declscope:shared // findings, recorded by transfer and fixpoint
type checkFinding struct {
	report bool
	//
	//declscope:private
	pos token.Pos
	//
	//declscope:private
	direct bool
}

// Checker is the abstract interpretation of one package.
type Checker struct {
	engine   *fixpointEngine
	reported map[token.Pos]bool
}

// NewChecker creates a checker for one package.
func NewChecker() *Checker {
	c := &Checker{engine: newFixpointEngine(), reported: make(map[token.Pos]bool)}
	// ZLC_ABSTRACT_MAX_ROUNDS lowers the round cap, for the
	// capped fallback test and its control.
	if n, err := strconv.Atoi(os.Getenv("ZLC_ABSTRACT_MAX_ROUNDS")); err == nil && n > 0 {
		c.engine.maxRoundsCap = n
	}
	return c
}

// CheckMayLog reports whether any function of the package may
// run a zerolog terminator or direct log call, directly, through
// an interface invoke, or through a func value: a package that
// cannot is not analyzed at all, however many contexts it has in
// scope. A synthetic wrapper is read through to the method it
// wraps.
func CheckMayLog(info *buildssa.SSA) bool {
	seen := make(map[*ssa.Function]bool)
	var scan func(fn *ssa.Function) bool
	scan = func(fn *ssa.Function) bool {
		if fn == nil || seen[fn] {
			return false
		}
		seen[fn] = true
		for _, anon := range fn.AnonFuncs {
			if scan(anon) {
				return true
			}
		}
		for _, block := range fn.Blocks {
			for _, instr := range block.Instrs {
				if closure, isClosure := instr.(*ssa.MakeClosure); isClosure {
					if fn, isFn := closure.Fn.(*ssa.Function); isFn && fn.Synthetic != "" && scan(fn) {
						return true
					}
				}
				call, isCall := instr.(ssa.CallInstruction)
				if !isCall {
					continue
				}
				cc := call.Common()
				if cc.IsInvoke() {
					return true
				}
				callee := cc.StaticCallee()
				if callee == nil {
					// A call through a value logs only
					// where the literal it runs is: in
					// this package, scanned as an anon
					// function, or in another, where
					// its terminator is not reported
					// here.
					continue
				}
				if tf, isFunc := callee.Object().(*types.Func); isFunc {
					if zerologapi.Classify(tf).Kind != zerologapi.KindOther ||
						zerologapi.IsZerologFunc(tf) {
						return true
					}
				}
				if callee.Synthetic != "" && scan(callee) {
					return true
				}
			}
		}
		return false
	}
	for _, fn := range info.SrcFuncs {
		if scan(fn) {
			return true
		}
	}
	if info.Pkg != nil {
		return scan(info.Pkg.Func("init"))
	}
	return false
}

// Analyze runs the analysis over the package of info, from roots:
// the functions with a context in scope, which CheckFunction
// reports from. Only functions reachable from a root, plus init,
// are analyzed.
func (c *Checker) Analyze(info *buildssa.SSA, roots map[*ssa.Function]bool) {
	start := time.Now()
	c.engine.analyze(info, roots)
	if os.Getenv("ZLC_ABSTRACT_DEBUG") != "" {
		pkg := ""
		if info.Pkg != nil && info.Pkg.Pkg != nil {
			pkg = info.Pkg.Pkg.Path()
		}
		funcs, objects, rounds, capped := c.engine.fixpointStats()
		fmt.Fprintf(os.Stderr, "abstract %s funcs=%d objects=%d rounds=%d capped=%v %s\n",
			pkg, funcs, objects, rounds, capped, time.Since(start).Round(time.Millisecond))
	}
	c.engine.fixpointRelease()
}

// Capped reports whether the analysis hit its round cap or
// its object cap: the state judged is below the least
// fixpoint, so CheckFunction reports every terminator rather
// than judging one silent. A gate run treats it as a failure
// instead, so a broken finiteness argument is loud in CI
// rather than a silent cap.
func (c *Checker) Capped() bool {
	return c.engine.fixpointCapped()
}

// CheckFunction passes each checkFinding in fn, a function that has
// ctxName in scope, to report, at most once per position.
func (c *Checker) CheckFunction(fn *ssa.Function, ctxName string, report func(pos token.Pos, msg string)) {
	scope := fn.Pkg.Pkg.Scope()
	// The findings of fn, and of every function it may call: a
	// terminator in a helper or a method-value wrapper is reached
	// from the context in scope here, as the current checker
	// reaches it by following the call.
	reachable := map[*ssa.Function]bool{fn: true}
	queue := []*ssa.Function{fn}
	for len(queue) > 0 {
		cur := queue[0]
		queue = queue[1:]
		for callee := range c.engine.callEdges[cur] {
			if !reachable[callee] {
				reachable[callee] = true
				queue = append(queue, callee)
			}
		}
	}
	callees := make([]*ssa.Function, 0, len(reachable))
	for callee := range reachable {
		callees = append(callees, callee)
	}
	sort.Slice(callees, func(i, j int) bool {
		if callees[i].Pos() != callees[j].Pos() {
			return callees[i].Pos() < callees[j].Pos()
		}
		return callees[i].String() < callees[j].String()
	})
	for _, callee := range callees {
		if callee != fn && checkHasContextValue(callee) {
			// It is checked in its own scope, under its own
			// context name.
			continue
		}
		findings := make(map[ssa.Instruction]checkFinding)
		for instr, f := range c.engine.findings[callee] {
			findings[instr] = f
		}
		for instr, f := range c.engine.extraFindings[callee] {
			if cur, ok := findings[instr]; ok {
				f.report = f.report || cur.report
			}
			findings[instr] = f
		}
		ordered := make([]checkFinding, 0, len(findings))
		for _, f := range findings {
			ordered = append(ordered, f)
		}
		sort.Slice(ordered, func(i, j int) bool { return ordered[i].pos < ordered[j].pos })
		for _, f := range ordered {
			// A capped fixpoint has not reached the least
			// fixpoint: its state is below it, so a silent
			// verdict there can be a miss. Report every
			// terminator instead, erring toward reporting.
			if !f.report && !c.engine.fixpointCapped() || f.pos == token.NoPos || c.reported[f.pos] {
				continue
			}
			if callee == fn && !checkCtxInScopeAt(scope, ctxName, f.pos) {
				continue
			}
			c.reported[f.pos] = true
			format := checkMissingCtx
			if f.direct {
				format = checkDirectLogging
			}
			report(f.pos, fmt.Sprintf(format, ctxName))
		}
	}
}

// checkHasContextValue reports whether fn takes or captures a context:
// it is then a function with a context in scope of its own.
func checkHasContextValue(fn *ssa.Function) bool {
	for _, param := range fn.Params {
		if zerologapi.IsContextType(param.Type()) {
			return true
		}
	}
	for _, free := range fn.FreeVars {
		if zerologapi.IsContextType(free.Type()) {
			return true
		}
	}
	return false
}

// checkCtxInScopeAt reports whether the context name refers to a context
// at pos, of the same kind, as the current checker asks it.
func checkCtxInScopeAt(scope *types.Scope, ctxName string, pos token.Pos) bool {
	inner := cmp.Or(scope.Innermost(pos), scope)
	name, deref := strings.CutPrefix(ctxName, "*")
	_, obj := inner.LookupParent(name, pos)
	v, ok := obj.(*types.Var)
	if !ok || !zerologapi.IsContextType(v.Type()) {
		return false
	}
	_, isPtr := v.Type().Underlying().(*types.Pointer)
	return isPtr == deref
}

// record records the verdict at instr in this function.
//
//declscope:shared // findings, recorded by transfer and fixpoint
func (ctx *fixpointContext) checkRecord(instr ssa.Instruction, direct, report bool) {
	if instr == nil {
		return
	}
	pos := instr.Pos()
	if call, isCall := instr.(ssa.CallInstruction); isCall {
		pos = call.Common().Pos()
	}
	if cur, ok := ctx.findings[instr]; ok {
		report = report || cur.report
	}
	ctx.findings[instr] = checkFinding{pos: pos, direct: direct, report: report}
}

// verdict reports whether a terminator or direct log call on recv
// in state st is reported: silent only when every token recv may
// hold is nil, an domain.Object that must have context, or an domain.Object whose
// provenance is disabled alone.
//
//declscope:shared // findings, recorded by transfer and fixpoint
func (e *fixpointEngine) checkVerdict(recv domain.Value, st *domain.State) bool {
	if len(recv.Points.Tokens) == 0 {
		return true
	}
	for _, t := range recv.Points.Tokens {
		switch t {
		case domain.TokenNil:
		case domain.TokenUnknown:
			return true
		default:
			prov := e.ProvOf(st, int(t))
			if prov.MustHaveContext() || prov == domain.ProvDisabled {
				continue
			}
			return true
		}
	}
	return false
}
