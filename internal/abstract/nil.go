// Nil checks on SSA values.

package abstract

import (
	"go/token"

	"golang.org/x/tools/go/ssa"
)

// nilCheck recognizes v == nil and v != nil.
//
//declscope:shared // the transfer reads branch nil checks
func nilCheck(cond ssa.Value) (v ssa.Value, ok, negated bool) {
	bin, isBin := cond.(*ssa.BinOp)
	if !isBin || bin.Op != token.EQL && bin.Op != token.NEQ {
		return nil, false, false
	}
	for _, pair := range [][2]ssa.Value{{bin.X, bin.Y}, {bin.Y, bin.X}} {
		if c, isConst := pair[1].(*ssa.Const); isConst && c.Value == nil {
			return pair[0], true, bin.Op == token.NEQ
		}
	}
	return nil, false, false
}
