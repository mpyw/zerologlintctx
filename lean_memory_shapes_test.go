//go:build leanmodel

package zerologlintctx_test

type irSel struct {
	kind string
	n    int
}

type irPlace struct {
	root int
	path []irSel
}

func (ir *irProgram) placeOf(addr int) irPlace {
	op := ir.Ops[addr]
	switch op.Op {
	case "fieldAddr":
		p := ir.placeOf(op.Base)
		p.path = append(p.path, irSel{"field", op.K})
		return p
	case "indexAddr":
		p := ir.placeOf(op.Base)
		p.path = append(p.path, irSel{op.Ix, op.N})
		return p
	}
	return irPlace{root: addr}
}

// leanPlaceCover is Place.cover of the Lean model (Prog.lean) on the IR.
func leanPlaceCover(p, q irPlace) string {
	if p.root != q.root || len(q.path) < len(p.path) {
		return "none"
	}
	cover := "must"
	for i, s := range p.path {
		switch c := leanSelCover(s, q.path[i]); {
		case c == "none":
			return "none"
		case c == "may":
			cover = "may"
		}
	}
	return cover
}

// leanSelCover is Sel.cover of the Lean model (Prog.lean) on the IR.
func leanSelCover(s, o irSel) string {
	switch {
	case s.kind == "field" || o.kind == "field":
		if s.kind == o.kind && s.n == o.n {
			return "must"
		}
		return "none"
	case s.kind == "const" && o.kind == "const":
		if s.n == o.n {
			return "must"
		}
		return "none"
	case s.kind == "once" && o.kind == "once" && s.n == o.n:
		return "must"
	}
	return "may"
}

func memoryShapes(shapes map[string]int, res *programResult) {
	ir := res.ir
	has := map[string]bool{}
	made := map[int]bool{}
	for _, m := range ir.Made {
		made[m] = true
	}
	loopBlock := make([]bool, len(ir.Blocks))
	for b := range ir.Blocks {
		loopBlock[b] = reaches(b, b, func(x int) []int { return ir.Blocks[x].Succs })
	}
	var stores, loads []irPlace
	var storeOps []irOp
	for _, op := range ir.Ops {
		switch op.Op {
		case "store":
			stores = append(stores, ir.placeOf(op.Addr))
			storeOps = append(storeOps, op)
		case "load":
			loads = append(loads, ir.placeOf(op.Addr))
		}
	}
	for i, s := range stores {
		op := storeOps[i]
		if len(s.path) == 0 {
			has["store to a variable"] = true
			continue
		}
		last := s.path[len(s.path)-1]
		switch {
		case last.kind == "field":
			has["store to a field"] = true
			if last.n == 2 {
				has["Logger stored in a field"] = true
			}
		default:
			has["store to an element at "+map[string]string{
				"const": "a constant", "once": "a parameter", "many": "a loop counter"}[last.kind]] = true
		}
		if made[s.root] {
			has["store to a slice element"] = true
		}
		if !ir.Ops[s.root].Known {
			has["store through a pointer parameter"] = true
		}
		if ir.Ops[op.Val].Op == "nil" {
			has["nil stored"] = true
		}
	}
	for _, l := range loads {
		if !ir.Ops[l.root].Known {
			has["load through a pointer parameter"] = true
		}
		covers := map[string]bool{}
		for _, s := range stores {
			covers[leanPlaceCover(s, l)] = true
		}
		switch {
		case !covers["may"] && !covers["must"] && ir.Ops[l.root].Known && made[l.root]:
			has["read of a slice that no store reaches"] = true
		case !covers["may"] && !covers["must"] && ir.Ops[l.root].Known:
			has["read of a variable that no store reaches"] = true
		case !covers["may"] && !covers["must"]:
			has["read of a pointer parameter that no store reaches"] = true
		}
		for c := range covers {
			if c != "none" || len(stores) > 0 {
				has["store with cover "+c+" of a read"] = true
			}
		}
	}
	for b, blk := range ir.Blocks {
		for _, x := range blk.Instrs {
			if ir.Ops[x].Op == "root" && ir.Ops[x].Known && !made[x] && loopBlock[b] {
				has["variable made in a loop"] = true
			}
		}
	}
	for _, op := range ir.Ops {
		if op.Op == "call" && op.Recv != nil && ir.Ops[*op.Recv].Op == "load" {
			if a := ir.Ops[ir.Ops[*op.Recv].Addr]; a.Op == "fieldAddr" && a.K == 2 {
				has["Logger read from a field"] = true
			}
		}
	}
	for i, x := range ir.Terms {
		if ir.Ops[x].Op != "load" {
			continue
		}
		has["terminator read from memory"] = true
		shapes["terminator read from memory, "+res.verdicts[i]]++
	}
	for name := range has {
		shapes[name]++
	}
}
