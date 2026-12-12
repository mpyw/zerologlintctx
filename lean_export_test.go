//go:build leanmodel

package zerologlintctx_test

import (
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"reflect"
	"strings"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/analysis/passes/buildssa"
	"golang.org/x/tools/go/ssa"
)

// The program the Lean model reads is proof/ZerologLintCtx/Prog.lean. This
// file reads it from the SSA that go/ssa builds of a generated function, which
// is what the tracer reads too. Anything it cannot say in that shape, it
// refuses, so that a program is never held to the model for a part of it that
// the model does not have.

// irOp is an instruction of the Lean model's Prog.
type irOp struct {
	Op    string `json:"op"`
	Entry int    `json:"entry"`
	Recv  *int   `json:"recv"`
	Fresh bool   `json:"fresh"`
	Edges []int  `json:"edges"`
	// Param and Arg are those of a call of a func literal.
	Param int `json:"param"`
	Arg   int `json:"arg"`
	// Known tells that a root is a variable that the function makes, which
	// holds the zero value until it is stored to.
	Known bool `json:"known"`
	// Base is the address that a field or element is of, K its field, Ix
	// the kind of its index (const, once or many), and N the constant, or
	// the number of the parameter that the index is.
	Base int    `json:"base"`
	K    int    `json:"k"`
	Ix   string `json:"ix"`
	N    int    `json:"n"`
	// Addr and Val are those of a store, and Addr that of a load.
	Addr int `json:"addr"`
	Val  int `json:"val"`

	ClosureEntry int `json:"target"`
}

type irBlock struct {
	Preds     []int `json:"preds"`
	Phis      []int `json:"phis"`
	Instrs    []int `json:"instrs"`
	Succs     []int `json:"succs"`
	InClosure bool  `json:"clo"`
}

// irProgram is a function as the Lean model reads it, with the receivers
// of its terminators and where each terminator is called.
type irProgram struct {
	Ops    []irOp    `json:"ops"`
	Blocks []irBlock `json:"blocks"`
	// Made are the roots that make returns, which a read finds nothing for
	// when no store reaches it.
	Made      []int `json:"made"`
	Terms     []int `json:"terms"`
	TermLines []int `json:"-"`
}

// catalogKey names a function or method of zerolog as the Lean port does.
type catalogKey struct{ pkg, recv, name string }

// catalogEntry is what the Lean port says of an entry that the exporter needs.
type catalogEntry struct {
	index int
	kind  string
}

// exporter reads the SSA of one function, f of a generated package.
type exporter struct {
	fn      *ssa.Function
	catalog map[catalogKey]catalogEntry
	fset    *token.FileSet

	// lits are the func literals that return their parameter, and the id of
	// that parameter once a call of one has it.
	lits map[*ssa.Function]*int

	ops    []irOp
	ids    map[ssa.Value]int
	nils   []int // ids of the nil constants, which are defined at the top of the entry block
	nilIDs map[*ssa.Const]int

	stores    map[*ssa.Store]int
	recvLoads map[*ssa.Call]int

	onces map[*ssa.Parameter]int

	closures   map[*ssa.Function]*ssa.MakeClosure
	funcs      []*ssa.Function
	firstBlock map[*ssa.Function]int
	offChain   map[ssa.Value]bool
}

var errUnsupported = fmt.Errorf("unsupported")

// exportAnalyzer reads each function named f of a package, and has the
// catalog set before it runs.
var exportAnalyzer = &analysis.Analyzer{
	Name:       "leanexport",
	Doc:        "reads the SSA of a generated function into the Lean model's program",
	Requires:   []*analysis.Analyzer{buildssa.Analyzer},
	ResultType: reflect.TypeFor[*irProgram](),
	Run: func(pass *analysis.Pass) (any, error) {
		ssaInfo := pass.ResultOf[buildssa.Analyzer].(*buildssa.SSA)
		for _, fn := range ssaInfo.SrcFuncs {
			if fn.Name() != "f" {
				continue
			}
			e := &exporter{
				fn: fn, catalog: exportCatalog, fset: pass.Fset,
				ids: map[ssa.Value]int{}, nilIDs: map[*ssa.Const]int{}, stores: map[*ssa.Store]int{},
				recvLoads: map[*ssa.Call]int{}, onces: map[*ssa.Parameter]int{},
				offChain: map[ssa.Value]bool{},
			}
			return e.export()
		}
		return nil, fmt.Errorf("no function f")
	},
}

// exportCatalog is the Lean port, by name. A test sets it before it runs the
// exporter.
var exportCatalog map[catalogKey]catalogEntry

func (e *exporter) export() (*irProgram, error) {
	if err := e.scanLiterals(); err != nil {
		return nil, err
	}
	for _, p := range e.fn.Params {
		if isRootParam(p.Type()) {
			e.ids[p] = len(e.ops)
			e.ops = append(e.ops, irOp{Op: "root", Edges: []int{}})
		}
	}
	if err := e.assignAll(e.fn); err != nil {
		return nil, err
	}
	if err := e.bindFreeVars(); err != nil {
		return nil, err
	}
	for _, g := range e.funcs[1:] {
		if err := e.assignAll(g); err != nil {
			return nil, err
		}
	}
	prog := &irProgram{Terms: []int{}, Made: []int{}}
	for _, fn := range e.funcs {
		first := e.firstBlock[fn]
		for _, b := range fn.Blocks {
			blk := irBlock{Preds: []int{}, Phis: []int{}, Instrs: []int{}, Succs: []int{}, InClosure: fn != e.fn}
			for _, p := range b.Preds {
				blk.Preds = append(blk.Preds, first+p.Index)
			}
			for _, s := range b.Succs {
				blk.Succs = append(blk.Succs, first+s.Index)
			}
			for _, in := range b.Instrs {
				if err := e.emit(prog, &blk, in); err != nil {
					return nil, err
				}
			}
			prog.Blocks = append(prog.Blocks, blk)
		}
	}
	// A nil constant is defined at the top of the entry block: it is not an
	// instruction in go/ssa.
	if len(prog.Blocks) > 0 {
		prog.Blocks[0].Instrs = append(append([]int{}, e.nils...), prog.Blocks[0].Instrs...)
	}
	prog.Ops = e.ops
	return prog, nil
}

func (e *exporter) assignAll(fn *ssa.Function) error {
	for _, b := range fn.Blocks {
		for _, in := range b.Instrs {
			if err := e.assign(in); err != nil {
				return err
			}
		}
	}
	return nil
}

func (e *exporter) bindFreeVars() error {
	for _, g := range e.funcs[1:] {
		mc := e.closures[g]
		for i, fv := range g.FreeVars {
			bound := mc.Bindings[i]
			switch id, ok := e.ids[bound]; {
			case ok:
				e.ids[fv] = id
			case e.offChain[bound]:
				e.offChain[fv] = true
			default:
				return fmt.Errorf("%w: variable %s that %s captures", errUnsupported, bound.Name(), g.Name())
			}
		}
	}
	return nil
}

func (e *exporter) closureCalled(call *ssa.Call) (*ssa.Function, bool) {
	mc, ok := call.Call.Value.(*ssa.MakeClosure)
	if !ok {
		return nil, false
	}
	g := mc.Fn.(*ssa.Function)
	_, isClosure := e.closures[g]
	return g, isClosure
}

func (e *exporter) emit(prog *irProgram, blk *irBlock, in ssa.Instruction) error {
	switch in := in.(type) {
	case *ssa.Call:
		if _, ok := e.closureCalled(in); ok {
			blk.Instrs = append(blk.Instrs, e.ids[in])
			return nil
		}
		if lit := e.literalOf(in); lit != nil {
			arg, err := e.resolve(in.Call.Args[0])
			if err != nil {
				return err
			}
			id := e.ids[in]
			e.ops[id].Arg = arg
			e.ops[*e.lits[lit]].Edges = append(e.ops[*e.lits[lit]].Edges, arg)
			blk.Instrs = append(blk.Instrs, id)
			return nil
		}
		ce, ok, err := e.catalogOf(in)
		if err != nil {
			return err
		}
		if !ok {
			return e.allowedForeignCall(in)
		}
		recv, err := e.receiverOf(in)
		if err != nil {
			return err
		}
		if load, ok := e.recvLoads[in]; ok {
			addr, err := e.address(in.Call.Args[0])
			if err != nil {
				return err
			}
			e.ops[load].Addr = addr
			blk.Instrs = append(blk.Instrs, load)
		}
		if ce.kind == "terminator" {
			if recv == nil {
				return fmt.Errorf("%w: terminator without a receiver", errUnsupported)
			}
			prog.Terms = append(prog.Terms, *recv)
			prog.TermLines = append(prog.TermLines, e.fset.Position(in.Common().Pos()).Line)
			return nil
		}
		id := e.ids[in]
		e.ops[id].Recv = recv
		e.ops[id].Fresh = e.lastArgIsFreshContext(in)
		blk.Instrs = append(blk.Instrs, id)
	case *ssa.MakeClosure:
		blk.Instrs = append(blk.Instrs, e.ids[in])
	case *ssa.Phi:
		if !isChainType(in.Type()) {
			return nil
		}
		id := e.ids[in]
		for _, edge := range in.Edges {
			c, err := e.resolve(edge)
			if err != nil {
				return err
			}
			e.ops[id].Edges = append(e.ops[id].Edges, c)
		}
		blk.Phis = append(blk.Phis, id)
	case *ssa.Alloc:
		if blk.InClosure && !e.offChain[in] {
			return fmt.Errorf("%w: variable made in a closure", errUnsupported)
		}
		if !e.offChain[in] {
			blk.Instrs = append(blk.Instrs, e.ids[in])
		}
	case *ssa.MakeSlice:
		if blk.InClosure {
			return fmt.Errorf("%w: slice made in a closure", errUnsupported)
		}
		blk.Instrs = append(blk.Instrs, e.ids[in])
		prog.Made = append(prog.Made, e.ids[in])
	case *ssa.FieldAddr:
		base, err := e.address(in.X)
		if err != nil {
			return err
		}
		id := e.ids[in]
		e.ops[id].Base = base
		e.ops[id].K = in.Field
	case *ssa.IndexAddr:
		base, err := e.address(in.X)
		if err != nil {
			return err
		}
		id := e.ids[in]
		e.ops[id].Base = base
		return e.setIndex(&e.ops[id], in.Index)
	case *ssa.Store:
		id, ok := e.stores[in]
		if !ok {
			return nil
		}
		if blk.InClosure {
			return fmt.Errorf("%w: store in a closure", errUnsupported)
		}
		addr, err := e.address(in.Addr)
		if err != nil {
			return err
		}
		val, err := e.resolve(in.Val)
		if err != nil {
			return err
		}
		e.ops[id].Addr = addr
		e.ops[id].Val = val
		blk.Instrs = append(blk.Instrs, id)
	case *ssa.UnOp:
		id, ok := e.ids[in]
		if !ok {
			return nil
		}
		addr, err := e.address(in.X)
		if err != nil {
			return err
		}
		e.ops[id].Addr = addr
		blk.Instrs = append(blk.Instrs, id)
	case *ssa.If, *ssa.Jump, *ssa.Return, *ssa.DebugRef:
	case *ssa.BinOp:
		// The counter of a loop over an int.
		if b, ok := in.X.Type().Underlying().(*types.Basic); !ok || b.Info()&types.IsInteger == 0 {
			return fmt.Errorf("%w: instruction %s", errUnsupported, in)
		}
	default:
		return fmt.Errorf("%w: instruction %s", errUnsupported, in)
	}
	return nil
}

func (e *exporter) assign(in ssa.Instruction) error {
	add := func(v ssa.Value, op string) {
		e.ids[v] = len(e.ops)
		e.ops = append(e.ops, irOp{Op: op, Edges: []int{}})
	}
	switch in := in.(type) {
	case *ssa.MakeClosure:
		e.ids[in] = len(e.ops)
		e.ops = append(e.ops, irOp{Op: "mkClosure", ClosureEntry: e.firstBlock[in.Fn.(*ssa.Function)], Edges: []int{}})
	case *ssa.Call:
		if g, ok := e.closureCalled(in); ok {
			e.ids[in] = len(e.ops)
			e.ops = append(e.ops, irOp{Op: "callFn", ClosureEntry: e.firstBlock[g], Edges: []int{}})
			return nil
		}
		if lit := e.literalOf(in); lit != nil {
			if *e.lits[lit] < 0 {
				*e.lits[lit] = len(e.ops)
				e.ops = append(e.ops, irOp{Op: "litParam", Edges: []int{}})
			}
			e.ids[in] = len(e.ops)
			e.ops = append(e.ops, irOp{Op: "litCall", Param: *e.lits[lit], Edges: []int{}})
			return nil
		}
		ce, ok, err := e.catalogOf(in)
		if err != nil {
			return err
		}
		if !ok {
			return nil
		}
		if in.Call.StaticCallee().Signature.Recv() != nil && len(in.Call.Args) > 0 && isAddress(in.Call.Args[0]) {
			e.recvLoads[in] = len(e.ops)
			e.ops = append(e.ops, irOp{Op: "load", Edges: []int{}})
		}
		if ce.kind != "terminator" {
			e.ids[in] = len(e.ops)
			e.ops = append(e.ops, irOp{Op: "call", Entry: ce.index, Edges: []int{}})
		}
	case *ssa.Phi:
		if isChainType(in.Type()) {
			add(in, "phi")
		}
	case *ssa.Alloc:
		if !holdsChain(in.Type().(*types.Pointer).Elem()) {
			e.offChain[in] = true
			return nil
		}
		add(in, "root")
		e.ops[e.ids[in]].Known = true
	case *ssa.MakeSlice:
		if !holdsChain(in.Type().Underlying().(*types.Slice).Elem()) {
			return fmt.Errorf("%w: slice %s", errUnsupported, in.Name())
		}
		add(in, "root")
		e.ops[e.ids[in]].Known = true
	case *ssa.FieldAddr:
		add(in, "fieldAddr")
	case *ssa.IndexAddr:
		add(in, "indexAddr")
	case *ssa.Store:
		if e.offChain[in.Addr] {
			return nil
		}
		if !isChainType(in.Val.Type()) {
			return fmt.Errorf("%w: store of %s", errUnsupported, in.Val.Type())
		}
		e.stores[in] = len(e.ops)
		e.ops = append(e.ops, irOp{Op: "store", Edges: []int{}})
	case *ssa.UnOp:
		if e.offChain[in.X] {
			return nil
		}
		if in.Op != token.MUL || !isChainType(in.Type()) {
			return fmt.Errorf("%w: unary %s", errUnsupported, in)
		}
		add(in, "load")
	}
	return nil
}

func isCapturingClosure(g *ssa.Function) bool {
	return len(g.Params) == 0 && g.Signature.Results().Len() == 0 && len(g.FreeVars) > 0 && len(g.AnonFuncs) == 0
}

func returnsItsParameter(g *ssa.Function) bool {
	if len(g.Params) != 1 || len(g.FreeVars) != 0 || len(g.Blocks) != 1 || len(g.Blocks[0].Instrs) != 1 {
		return false
	}
	ret, isRet := g.Blocks[0].Instrs[0].(*ssa.Return)
	return isRet && len(ret.Results) == 1 && ret.Results[0] == ssa.Value(g.Params[0])
}

func (e *exporter) scanLiterals() error {
	e.lits = map[*ssa.Function]*int{}
	e.closures = map[*ssa.Function]*ssa.MakeClosure{}
	e.funcs = []*ssa.Function{e.fn}
	e.firstBlock = map[*ssa.Function]int{e.fn: 0}
	next := len(e.fn.Blocks)
	for _, g := range e.fn.AnonFuncs {
		if isCapturingClosure(g) {
			e.closures[g] = nil
			e.funcs = append(e.funcs, g)
			e.firstBlock[g] = next
			next += len(g.Blocks)
			continue
		}
		if !returnsItsParameter(g) {
			return fmt.Errorf("%w: func literal %s is neither one that returns its parameter nor a closure", errUnsupported, g.Name())
		}
		id := -1
		e.lits[g] = &id
	}
	for _, b := range e.fn.Blocks {
		for _, in := range b.Instrs {
			if mc, isMake := in.(*ssa.MakeClosure); isMake {
				g := mc.Fn.(*ssa.Function)
				if made, isClosure := e.closures[g]; !isClosure || made != nil {
					return fmt.Errorf("%w: closure of %s", errUnsupported, g.Name())
				}
				e.closures[g] = mc
				calls := 0
				for _, ref := range *mc.Referrers() {
					call, isCall := ref.(*ssa.Call)
					if !isCall || call.Call.Value != ssa.Value(mc) {
						return fmt.Errorf("%w: closure %s is used but for a call", errUnsupported, mc.Fn.Name())
					}
					calls++
				}
				if calls == 0 {
					return fmt.Errorf("%w: closure %s is never called", errUnsupported, mc.Fn.Name())
				}
				continue
			}
			for _, op := range in.Operands(nil) {
				g, isFn := (*op).(*ssa.Function)
				if !isFn || e.lits[g] == nil {
					continue
				}
				call, isCall := in.(*ssa.Call)
				if !isCall || call.Call.Value != ssa.Value(g) {
					return fmt.Errorf("%w: func literal %s is used but for a call", errUnsupported, g.Name())
				}
			}
		}
	}
	for _, g := range e.funcs[1:] {
		if e.closures[g] == nil {
			return fmt.Errorf("%w: closure %s is not made where it is written", errUnsupported, g.Name())
		}
	}
	return nil
}

// literalOf is the func literal that call runs, when it is one of those.
func (e *exporter) literalOf(call *ssa.Call) *ssa.Function {
	g := call.Call.StaticCallee()
	if g == nil || e.lits[g] == nil {
		return nil
	}
	return g
}

// catalogOf finds the Lean port's entry for a call of zerolog. ok is false
// for a call of anything else, which is allowed for a few functions only.
func (e *exporter) catalogOf(call *ssa.Call) (catalogEntry, bool, error) {
	callee := call.Call.StaticCallee()
	if callee == nil {
		return catalogEntry{}, false, fmt.Errorf("%w: dynamic call %s", errUnsupported, call)
	}
	obj, ok := callee.Object().(*types.Func)
	if !ok || obj.Pkg() == nil {
		return catalogEntry{}, false, nil
	}
	var pkg string
	switch obj.Pkg().Path() {
	case "github.com/rs/zerolog":
		pkg = "zerolog"
	case "github.com/rs/zerolog/log":
		pkg = "log"
	default:
		return catalogEntry{}, false, nil
	}
	recv := "none"
	if r := obj.Type().(*types.Signature).Recv(); r != nil {
		t := r.Type()
		if p, ok := t.(*types.Pointer); ok {
			t = p.Elem()
		}
		n, ok := t.(*types.Named)
		if !ok {
			return catalogEntry{}, false, fmt.Errorf("%w: receiver of %s", errUnsupported, obj.FullName())
		}
		recv = strings.ToLower(n.Obj().Name())
	}
	ce, ok := e.catalog[catalogKey{pkg, recv, obj.Name()}]
	if !ok {
		return catalogEntry{}, false, fmt.Errorf("%w: %s is not in the Lean port", errUnsupported, obj.FullName())
	}
	return ce, true, nil
}

// allowedForeignCall accepts the calls of the standard library that a
// generated function makes to give a context, and nothing else.
func (e *exporter) allowedForeignCall(call *ssa.Call) error {
	switch call.Call.StaticCallee().String() {
	case "context.Background", "context.TODO":
		return nil
	}
	return fmt.Errorf("%w: call of %s", errUnsupported, call.Call.StaticCallee())
}

// lastArgIsFreshContext reports whether a call is given context.Background()
// or TODO(), which a Ctx call must not be given in place of the context in
// scope.
func (e *exporter) lastArgIsFreshContext(call *ssa.Call) bool {
	args := call.Call.Args
	if len(args) == 0 {
		return false
	}
	arg, ok := args[len(args)-1].(*ssa.Call)
	if !ok || arg.Call.StaticCallee() == nil {
		return false
	}
	switch arg.Call.StaticCallee().String() {
	case "context.Background", "context.TODO":
		return true
	}
	return false
}

// receiverOf is the id of the receiver of a call of a method, and nil for a
// function.
func (e *exporter) receiverOf(call *ssa.Call) (*int, error) {
	callee := call.Call.StaticCallee()
	if callee.Signature.Recv() == nil {
		return nil, nil
	}
	if len(call.Call.Args) == 0 {
		return nil, fmt.Errorf("%w: method call without a receiver", errUnsupported)
	}
	if load, ok := e.recvLoads[call]; ok {
		return &load, nil
	}
	id, err := e.resolve(call.Call.Args[0])
	if err != nil {
		return nil, err
	}
	return &id, nil
}

func (e *exporter) resolve(v ssa.Value) (int, error) {
	switch v := v.(type) {
	case *ssa.Call, *ssa.Phi, *ssa.UnOp:
		id, ok := e.ids[v]
		if !ok {
			return 0, fmt.Errorf("%w: %s is not in the model", errUnsupported, v.Name())
		}
		return id, nil
	case *ssa.Const:
		if !v.IsNil() {
			return 0, fmt.Errorf("%w: constant %s", errUnsupported, v)
		}
		if id, ok := e.nilIDs[v]; ok {
			return id, nil
		}
		id := len(e.ops)
		e.nilIDs[v] = id
		e.nils = append(e.nils, id)
		e.ops = append(e.ops, irOp{Op: "nil", Edges: []int{}})
		return id, nil
	}
	return 0, fmt.Errorf("%w: value %s (%T)", errUnsupported, v.Name(), v)
}

func (e *exporter) address(v ssa.Value) (int, error) {
	switch v.(type) {
	case *ssa.Alloc, *ssa.MakeSlice, *ssa.FieldAddr, *ssa.IndexAddr, *ssa.Parameter, *ssa.FreeVar:
		if id, ok := e.ids[v]; ok {
			return id, nil
		}
	}
	return 0, fmt.Errorf("%w: address %s", errUnsupported, v.Name())
}

func isAddress(v ssa.Value) bool {
	switch v.(type) {
	case *ssa.Alloc, *ssa.FieldAddr, *ssa.IndexAddr, *ssa.FreeVar:
		return true
	}
	return false
}

func (e *exporter) setIndex(op *irOp, index ssa.Value) error {
	switch idx := index.(type) {
	case *ssa.Const:
		if idx.Value == nil || idx.Value.Kind() != constant.Int {
			break
		}
		op.Ix, op.N = "const", int(idx.Int64())
		return nil
	case *ssa.Parameter:
		n, ok := e.onces[idx]
		if !ok {
			n = len(e.onces)
			e.onces[idx] = n
		}
		op.Ix, op.N = "once", n
		return nil
	case *ssa.Phi:
		if !inLoop(idx.Block()) {
			break
		}
		op.Ix = "many"
		return nil
	}
	return fmt.Errorf("%w: index %s", errUnsupported, index.Name())
}

func inLoop(b *ssa.BasicBlock) bool {
	seen := map[*ssa.BasicBlock]bool{}
	var visit func(*ssa.BasicBlock) bool
	visit = func(x *ssa.BasicBlock) bool {
		for _, s := range x.Succs {
			if s == b {
				return true
			}
			if !seen[s] {
				seen[s] = true
				if visit(s) {
					return true
				}
			}
		}
		return false
	}
	return visit(b)
}

func holdsChain(t types.Type) bool {
	if isChainType(t) {
		return true
	}
	switch u := t.Underlying().(type) {
	case *types.Struct:
		for f := range u.Fields() {
			if holdsChain(f.Type()) {
				return true
			}
		}
	case *types.Array:
		return holdsChain(u.Elem())
	case *types.Slice:
		return holdsChain(u.Elem())
	}
	return false
}

func isRootParam(t types.Type) bool {
	p, ok := t.(*types.Pointer)
	return ok && !isChainType(t) && holdsChain(p.Elem())
}

// isChainType reports whether t is a type of the chain: *Event, Logger,
// *Logger or Context of zerolog.
func isChainType(t types.Type) bool {
	if p, ok := t.(*types.Pointer); ok {
		t = p.Elem()
	}
	n, ok := t.(*types.Named)
	if !ok || n.Obj().Pkg() == nil || n.Obj().Pkg().Path() != "github.com/rs/zerolog" {
		return false
	}
	switch n.Obj().Name() {
	case "Event", "Logger", "Context":
		return true
	}
	return false
}
