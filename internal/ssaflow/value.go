// value.go is the SSA plumbing the rest of the package is built on: unwrapping
// a value, walking back to what a value derives from, ordering instructions in
// the control flow, and iterating instructions. The model of an address is in
// place.go, and stores and address comparison are in store.go and match.go.
//
// It joins the core namespace because every other file of the package stands
// on it.
//
//declscope:core
//declscope:shared

package ssaflow

import (
	"go/token"
	"iter"
	"slices"

	"golang.org/x/tools/go/ssa"
)

// UnwrapInner extracts the inner value from SSA wrapper types.
func UnwrapInner(v ssa.Value) ssa.Value {
	switch val := v.(type) {
	case *ssa.MakeInterface:
		return val.X
	case *ssa.ChangeType:
		return val.X
	case *ssa.TypeAssert:
		return val.X
	case *ssa.FieldAddr:
		return val.X
	case *ssa.Field:
		return val.X
	case *ssa.IndexAddr:
		return val.X
	case *ssa.Index:
		return val.X
	case *ssa.Lookup:
		return val.X
	}
	return nil
}

// derivesFrom reports whether found holds for v, or for a value v derives
// from: the receiver of a call (see CalleeReceiver), an edge of a Phi, or what next returns for
// any other value (nil to stop). Values in seen are not followed, and each
// value followed is added to it, so cycles end.
func derivesFrom(
	v ssa.Value,
	found func(ssa.Value) bool,
	next func(ssa.Value) ssa.Value,
	seen map[ssa.Value]bool,
) bool {
	if found(v) {
		return true
	}
	if seen[v] {
		return false
	}
	seen[v] = true

	switch val := v.(type) {
	case *ssa.Call:
		if recv := CalleeReceiver(&val.Call); recv != nil {
			return derivesFrom(recv, found, next, seen)
		}
		return false
	case *ssa.Phi:
		return slices.ContainsFunc(LiveEdgeValues(val), func(edge ssa.Value) bool {
			return derivesFrom(edge, found, next, seen)
		})
	}

	if inner := next(v); inner != nil {
		return derivesFrom(inner, found, next, seen)
	}
	return false
}

// unOpOperand returns the operand of a unary operation, or nil for any other
// value. As the next step of derivesFrom, it follows loads.
func unOpOperand(v ssa.Value) ssa.Value {
	if unop, ok := v.(*ssa.UnOp); ok {
		return unop.X
	}
	return nil
}

// Positions remembers the position of each instruction in its block.
// A block is indexed once, the first time one of its instructions is asked.
type Positions map[ssa.Instruction]int

// of returns the position of instr in its block.
func (p Positions) of(instr ssa.Instruction) int {
	if i, ok := p[instr]; ok {
		return i
	}
	for i, in := range instr.Block().Instrs {
		p[in] = i
	}
	return p[instr]
}

// Reaches reports whether b can run after a.
func (p Positions) Reaches(a, b ssa.Instruction) bool {
	return p.after(a)(b)
}

// after returns a test of whether an instruction can run after a. It finds
// the blocks that follow a once, for every instruction it is asked about.
func (p Positions) after(a ssa.Instruction) func(ssa.Instruction) bool {
	following := p.following(a)
	return func(b ssa.Instruction) bool {
		return following[b.Block()] || a.Block() == b.Block() && p.of(a) < p.of(b)
	}
}

// following returns the blocks that can run after the block of a: its
// successors, theirs, and so on. The block of a is among them only in a loop.
func (p Positions) following(a ssa.Instruction) map[*ssa.BasicBlock]bool {
	following := make(map[*ssa.BasicBlock]bool)
	flow := LiveFlowOf(a.Parent())
	queue := slices.Clone(flow.Succs(a.Block()))
	for len(queue) > 0 {
		block := queue[0]
		queue = queue[1:]
		if following[block] {
			continue
		}
		following[block] = true
		queue = append(queue, flow.Succs(block)...)
	}
	return following
}

// NonNilAt reports whether v is not nil on every run that gets to at: every
// path to the block of at enters a block that only the arm of a branch on
// v != nil, or the else arm of one on v == nil, leads to. v is defined before
// the branch, so no path defines it again before at:
//
//	if e != nil {
//	    e.Ctx(ctx)          // e is not nil
//	}
//	if e == nil {
//	    return
//	}
//	e.Ctx(ctx)              // e is not nil
//
// A block entered from more than one block, or from both arms of a branch,
// says nothing of v.
func NonNilAt(v ssa.Value, at ssa.Instruction) bool {
	for b := at.Block(); b != nil; b = b.Idom() {
		if len(b.Preds) == 1 && nonNilInto(b.Preds[0], b, v) {
			return true
		}
	}
	return false
}

// nonNilInto reports whether pred enters b only when v is not nil: pred ends
// with a branch on a comparison of v and nil, and b is the arm where they
// differ.
//
//declscope:private // NonNilAt's step, which no other file needs
func nonNilInto(pred, b *ssa.BasicBlock, v ssa.Value) bool {
	br, ok := pred.Instrs[len(pred.Instrs)-1].(*ssa.If)
	if !ok || pred.Succs[0] == pred.Succs[1] {
		return false
	}
	cmp, ok := br.Cond.(*ssa.BinOp)
	if !ok || (cmp.X != v || !IsNilConst(cmp.Y)) && (cmp.Y != v || !IsNilConst(cmp.X)) {
		return false
	}
	switch cmp.Op {
	case token.NEQ:
		return b == pred.Succs[0]
	case token.EQL:
		return b == pred.Succs[1]
	}
	return false
}

// IsNilConst checks if a value is a nil constant.
func IsNilConst(v ssa.Value) bool {
	c, ok := v.(*ssa.Const)
	return ok && c.Value == nil
}

// parentFunc returns the function an SSA value belongs to, for an
// instruction or a parameter.
func parentFunc(v ssa.Value) *ssa.Function {
	switch v := v.(type) {
	case ssa.Instruction:
		return v.Parent()
	case *ssa.Parameter:
		return v.Parent()
	}
	return nil
}

// InstrsIn yields every instruction of fn, in block order.
func InstrsIn(fn *ssa.Function) iter.Seq[ssa.Instruction] {
	return func(yield func(ssa.Instruction) bool) {
		for _, block := range fn.Blocks {
			for _, instr := range block.Instrs {
				if !yield(instr) {
					return
				}
			}
		}
	}
}
