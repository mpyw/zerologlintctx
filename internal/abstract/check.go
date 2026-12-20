package abstract

import (
	"cmp"
	"fmt"
	"go/token"
	"go/types"
	"os"
	"strconv"
	"strings"

	"golang.org/x/tools/go/analysis/passes/buildssa"
	"golang.org/x/tools/go/ssa"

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
//declscope:shared // fixpoint.go use it across the abstract interpretation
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

// Analyze runs the analysis over the package of info.
func (c *Checker) Analyze(info *buildssa.SSA) {
	c.engine.analyze(info)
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
	for callee := range reachable {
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
		for _, f := range findings {
			// A capped fixpoint has not reached the least
			// fixpoint: its state is below it, so a silent
			// verdict there can be a miss. Report every
			// terminator instead, erring toward reporting.
			if !f.report && !c.engine.capped || f.pos == token.NoPos || c.reported[f.pos] {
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
//declscope:shared // fixpoint.go, transfer.go use it across the abstract interpretation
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
// hold is nil, an domainObject that must have context, or an domainObject whose
// provenance is disabled alone.
//
//declscope:shared // fixpoint.go, transfer.go use it across the abstract interpretation
func (e *fixpointEngine) checkVerdict(recv domainValue, st *domainState) bool {
	if len(recv.tokens) == 0 {
		return true
	}
	for _, t := range recv.tokens {
		switch t {
		case domainTokenNil:
		case domainTokenUnknown:
			return true
		default:
			prov := e.domainProvOf(st, t)
			if prov.mustHaveContext() || prov == domainProvDisabled {
				continue
			}
			return true
		}
	}
	return false
}
