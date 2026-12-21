//declscope:namespace fixpoint

package abstract

import (
	"golang.org/x/tools/go/ssa"

	"github.com/mpyw/zerologlintctx/internal/abstract/domain"
)

// summarize builds the summary of fn from the states and writes of
// its last analysis.
func (ctx *fixpointContext) summarize(reachable []bool, blockWrites []*fixpointWriteSet) *functionSummary {
	sum := &functionSummary{
		ret: ctx.ret, hasRet: ctx.hasRet,
		mayCells: make(map[domain.Cell]bool), mustCells: make(map[domain.Cell]bool),
		mayProv: make(map[int]bool), mustProv: make(map[int]bool),
	}
	for _, w := range blockWrites {
		for c := range w.cells {
			sum.mayCells[c] = true
			if ctx.e.writtenCells[ctx.fn] == nil {
				ctx.e.writtenCells[ctx.fn] = make(map[domain.Cell]bool)
			}
			ctx.e.writtenCells[ctx.fn][c] = true
		}
		for obj := range w.prov {
			sum.mayProv[obj] = true
		}
	}
	// Must-writes: intersection over the paths from the entry to a
	// return. A block that no run reaches constrains nothing.
	// The write sets are bitsets over the writes of the function,
	// cells first, then provenances: the intersection is over
	// every block on every round of the dataflow, and a map union
	// per block per round is the summary's cost on a large
	// function, not the transfer's.
	cellIndex := make(map[domain.Cell]int, len(sum.mayCells))
	cells := make([]domain.Cell, 0, len(sum.mayCells))
	for c := range sum.mayCells {
		cellIndex[c] = len(cells)
		cells = append(cells, c)
	}
	provIndex := make(map[int]int, len(sum.mayProv))
	provs := make([]int, 0, len(sum.mayProv))
	for obj := range sum.mayProv {
		provIndex[obj] = len(provs)
		provs = append(provs, obj)
	}
	words := (len(cells) + len(provs) + 63) / 64
	blockBits := make([][]uint64, len(ctx.fn.Blocks))
	for i, w := range blockWrites {
		bits := make([]uint64, words)
		for c := range w.cells {
			j := cellIndex[c]
			bits[j/64] |= 1 << uint(j%64)
		}
		for obj := range w.prov {
			j := len(cells) + provIndex[obj]
			bits[j/64] |= 1 << uint(j%64)
		}
		blockBits[i] = bits
	}
	mustIn := make([][]uint64, len(ctx.fn.Blocks))
	// A nil mustIn is "every write", the top of the lattice.
	mustIn[0] = make([]uint64, words)
	if ctx.fn.Recover != nil {
		mustIn[ctx.fn.Recover.Index] = make([]uint64, words)
	}
	out := make([]uint64, words)
	for changed := true; changed; {
		changed = false
		for _, b := range ctx.fn.Blocks {
			if !reachable[b.Index] || mustIn[b.Index] == nil {
				continue
			}
			for i := range out {
				out[i] = mustIn[b.Index][i] | blockBits[b.Index][i]
			}
			for _, succ := range b.Succs {
				if !reachable[succ.Index] {
					continue
				}
				if mustIn[succ.Index] == nil {
					mustIn[succ.Index] = make([]uint64, words)
					copy(mustIn[succ.Index], out)
					changed = true
					continue
				}
				for i := range out {
					if joined := mustIn[succ.Index][i] & out[i]; joined != mustIn[succ.Index][i] {
						mustIn[succ.Index][i] = joined
						changed = true
					}
				}
			}
		}
	}
	var must []uint64
	for _, b := range ctx.fn.Blocks {
		if !reachable[b.Index] || mustIn[b.Index] == nil {
			continue
		}
		returns := false
		for _, instr := range b.Instrs {
			if _, isReturn := instr.(*ssa.Return); isReturn {
				returns = true
			}
		}
		if !returns {
			continue
		}
		if must == nil {
			must = make([]uint64, words)
			for i := range must {
				must[i] = mustIn[b.Index][i] | blockBits[b.Index][i]
			}
			continue
		}
		for i := range must {
			must[i] &= mustIn[b.Index][i] | blockBits[b.Index][i]
		}
	}
	for j, c := range cells {
		if must != nil && must[j/64]&(1<<uint(j%64)) != 0 {
			sum.mustCells[c] = true
		}
	}
	for j, obj := range provs {
		k := len(cells) + j
		if must != nil && must[k/64]&(1<<uint(k%64)) != 0 {
			sum.mustProv[obj] = true
		}
	}
	// The exit state, kept to what the function may write.
	exit := domain.BottomState()
	for _, ret := range ctx.returnStates {
		exit.JoinInto(&ctx.e.ObjectTable, ret, true)
	}
	if !exit.Bottom {
		filtered := domain.NewState()
		filtered.Cells = make(map[domain.Cell]domain.Value, len(sum.mayCells))
		filtered.Prov = make(map[int]domain.Prov, len(sum.mayProv))
		filtered.Concurrent = make(map[int]bool, len(exit.Concurrent))
		filtered.MustCells = make(map[string]domain.MustCell, len(exit.MustCells))
		filtered.MustProv = make(map[string]domain.Prov, len(exit.MustProv))
		filtered.MustAlias = make(map[string]domain.MustAlias, len(exit.MustAlias))
		for cell := range sum.mayCells {
			if val, ok := exit.Cells[cell]; ok {
				filtered.Cells[cell] = val
			}
		}
		for obj := range sum.mayProv {
			if p, ok := exit.Prov[obj]; ok {
				filtered.Prov[obj] = p
			}
		}
		for obj := range exit.Concurrent {
			filtered.Concurrent[obj] = true
		}
		// A must-write fact crosses back to a caller only where
		// this function wrote what it guards on every path to a
		// return: a fact carried into the entry is true at the
		// call that carried it, not after every call, and
		// installing it at another call would silence a read of
		// what that caller stored before the call.
		for key, fact := range exit.MustCells {
			written := len(fact.Cells) > 0
			for _, cell := range fact.Cells {
				if !sum.mustCells[cell] {
					written = false
				}
			}
			if written {
				filtered.MustCells[key] = fact
			}
		}
		for key, prov := range exit.MustProv {
			written := false
			for _, t := range domain.MustTokens(key) {
				if t >= 0 && sum.mustProv[int(t)] {
					written = true
				}
			}
			if written {
				filtered.MustProv[key] = prov
			}
		}
		for key, alias := range exit.MustAlias {
			filtered.MustAlias[key] = alias
		}
		// The exit weak layer holds only the weak writes this
		// function made, not the layer it inherited from its
		// entry: applying a summary joins its writes, and the
		// inherited layer is already in the caller, or reaches
		// it through the entry joins.
		weakCells := make(map[fixpointWeakCellWrite]bool)
		weakProv := make(map[fixpointWeakProvWrite]bool)
		for _, w := range blockWrites {
			for write := range w.weakCells {
				weakCells[write] = true
			}
			for write := range w.weakProv {
				weakProv[write] = true
			}
		}
		for write := range weakCells {
			if writers := exit.WeakCells[write.key]; writers != nil {
				if val, ok := writers.Writers[write.writer]; ok {
					filtered.WeakCellWrite(write.key, write.writer, val)
				}
			}
		}
		for write := range weakProv {
			if writers := exit.WeakProv[write.typeKey]; writers != nil {
				if prov, ok := writers.Writers[write.writer]; ok {
					filtered.WeakProvWrite(write.typeKey, write.writer, prov)
				}
			}
		}
		exit = filtered
	}
	sum.exit = exit
	return sum
}
