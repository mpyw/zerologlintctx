//go:build leanmodel

//declscope:namespace export

package zerologlintctx_test

import (
	"encoding/json"
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"reflect"
	"strings"
	"testing"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/analysis/passes/buildssa"
	"golang.org/x/tools/go/ssa"

	"github.com/mpyw/zerologlintctx/internal/leanmodel"
)

// The program the Lean model reads is proof/ZerologLintCtx/Prog.lean. This
// file reads it from the SSA that go/ssa builds of a generated function, which
// is what the tracer reads too. Anything it cannot say in that shape, it
// refuses, so that a program is never held to the model for a part of it that
// the model does not have.

// exportedOp is an instruction of the Lean model's Prog.
//
//declscope:shared // the program tests and their memory shapes read the exported ops
type exportedOp struct {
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

//declscope:shared // the program tests read the blocks of what the exporter gives
type exportedBlock struct {
	Preds     []int `json:"preds"`
	Phis      []int `json:"phis"`
	Instrs    []int `json:"instrs"`
	Succs     []int `json:"succs"`
	InClosure bool  `json:"clo"`
	// NonNil is the value whose nil check the block is the arm of where it
	// is not nil (Block.nonNil), or nil.
	NonNil *int `json:"nonNil,omitempty"`
	// Branch is what the block tests at its end, when it leads to two blocks
	// and the model can run the test. The Lean program has no place for it: a
	// run of Prog.step may go either way.
	Branch *exportedBranch `json:"branch,omitempty"`
}

// exportedBranch is the condition c0, c1 or c2 of the function, by its number,
// or a check whether a value is nil, or is not when Eq is false.
type exportedBranch struct {
	Cond *int `json:"cond,omitempty"`
	Nil  *int `json:"nil,omitempty"`
	Eq   bool `json:"eq"`
}

// exportedProgram is a function as the Lean model reads it, with the receivers
// of its terminators and where each terminator is called.
//
//declscope:shared // the program tests and their shapes read what the exporter gives
type exportedProgram struct {
	Ops    []exportedOp    `json:"ops"`
	Blocks []exportedBlock `json:"blocks"`
	// Made are the roots that make returns. The model takes them as it takes
	// variables (#411); the floors count the reads of them.
	Made []int `json:"made"`
	// Escapes are the first blocks of the closures that are started with go,
	// passed to a call, or stored, which may run at any point after they are
	// made.
	Escapes   []int `json:"escapes"`
	Terms     []int `json:"terms"`
	TermLines []int `json:"-"`
	// TermCalls are the ids of the calls of the terminators, which are
	// calls of the catalog in their blocks, and give no value.
	TermCalls []int `json:"-"`
	// TermDeferred tells, for each terminator, that a defer runs it.
	TermDeferred []bool `json:"-"`
	// OutsideInPlace says why the program is not one that the Lean model of
	// Ctx in place reads (proof/ZerologLintCtx/InPlace.lean), when it has a
	// call of Event.Ctx and is not. Empty when it is.
	OutsideInPlace string `json:"-"`
}

// exportCatalogKey names a function or method of zerolog as the Lean port does.
type exportCatalogKey struct{ pkg, recv, name string }

// exportCatalogEntry is what the Lean port says of an entry that the exporter
// needs.
type exportCatalogEntry struct {
	index int
	kind  string
	// recv and result are the types the analyzer is told of, and same that
	// the result is the receiver.
	recv, result string
	same         bool
}

// exporter reads the SSA of one function, f of a generated package.
type exporter struct {
	fn      *ssa.Function
	catalog map[exportCatalogKey]exportCatalogEntry
	fset    *token.FileSet

	// lits are the func literals that return their parameter, and the id of
	// that parameter once a call of one has it.
	lits map[*ssa.Function]*int

	ops    []exportedOp
	ids    map[ssa.Value]int
	nils   []int // ids of the nil constants, which are defined at the top of the entry block
	nilIDs map[*ssa.Const]int

	stores    map[*ssa.Store]int
	defers    map[*ssa.Defer]int
	recvLoads map[ssa.CallInstruction]int

	onces map[*ssa.Parameter]int

	closures   map[*ssa.Function]*ssa.MakeClosure
	escapes    map[*ssa.Function]bool
	nested     map[*ssa.Function]bool // made in the body of a closure
	called     map[*ssa.Function]bool // only called where it is made
	funcs      []*ssa.Function
	firstBlock map[*ssa.Function]int
	offChain   map[ssa.Value]bool
}

var errExportUnsupported = fmt.Errorf("unsupported")

// exportAnalyzer reads each function named f of a package, and has the
// catalog set before it runs.
//
//declscope:shared // the program tests run it beside the analyzer
var exportAnalyzer = &analysis.Analyzer{
	Name:       "leanexport",
	Doc:        "reads the SSA of a generated function into the Lean model's program",
	Requires:   []*analysis.Analyzer{buildssa.Analyzer},
	ResultType: reflect.TypeFor[*exportedProgram](),
	Run: func(pass *analysis.Pass) (any, error) {
		ssaInfo := pass.ResultOf[buildssa.Analyzer].(*buildssa.SSA)
		for _, fn := range ssaInfo.SrcFuncs {
			if fn.Name() != "f" {
				continue
			}
			e := &exporter{
				fn: fn, catalog: exportCatalog, fset: pass.Fset,
				ids: map[ssa.Value]int{}, nilIDs: map[*ssa.Const]int{}, stores: map[*ssa.Store]int{}, defers: map[*ssa.Defer]int{},
				recvLoads: map[ssa.CallInstruction]int{}, onces: map[*ssa.Parameter]int{},
				offChain: map[ssa.Value]bool{},
			}
			return e.export()
		}
		return nil, fmt.Errorf("no function f")
	},
}

// exportCatalog is the Lean port, by name. A test sets it by setExportCatalog
// before it runs the exporter.
var exportCatalog map[exportCatalogKey]exportCatalogEntry

// setExportCatalog sets exportCatalog to the port of zerolog that the Lean
// model has.
//
//declscope:shared // each program test sets the catalog before it runs the exporter
func setExportCatalog(t *testing.T) {
	t.Helper()
	answers := leanmodel.Ask(t, []map[string]any{{"fn": "catalog"}})
	var entries []struct {
		Pkg    string `json:"pkg"`
		Recv   string `json:"recv"`
		Name   string `json:"name"`
		Kind   string `json:"kind"`
		Result string `json:"result"`
		Same   bool   `json:"same"`
	}
	if err := json.Unmarshal(answers[0], &entries); err != nil {
		t.Fatal(err)
	}
	catalog := make(map[exportCatalogKey]exportCatalogEntry, len(entries))
	for i, e := range entries {
		catalog[exportCatalogKey{e.Pkg, e.Recv, e.Name}] = exportCatalogEntry{
			index: i, kind: e.Kind, recv: e.Recv, result: e.Result, same: e.Same,
		}
	}
	exportCatalog = catalog
}

// exportCatalogIndex returns the index in the Lean port of a function or
// method of zerolog, which the exporter gives as the entry of a call.
//
//declscope:shared // the program tests find the calls of one entry by it
func exportCatalogIndex(pkg, recv, name string) (int, bool) {
	e, ok := exportCatalog[exportCatalogKey{pkg, recv, name}]
	return e.index, ok
}

func (e *exporter) export() (*exportedProgram, error) {
	if err := e.scanLiterals(); err != nil {
		return nil, err
	}
	for _, p := range e.fn.Params {
		if e.isRootParam(p.Type()) {
			e.ids[p] = len(e.ops)
			e.ops = append(e.ops, exportedOp{Op: "root", Edges: []int{}})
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
	prog := &exportedProgram{Terms: []int{}, Made: []int{}, TermCalls: []int{}, TermDeferred: []bool{}}
	for _, fn := range e.funcs {
		first := e.firstBlock[fn]
		for _, b := range fn.Blocks {
			// The recover block of a closure that defers is not in its body:
			// a run never enters it, since nothing leads to it and the model
			// has no panics, and a block of a body with nothing before it is
			// the entry of a closure (Prog.wfClo). The recover block of f is
			// such a block of the function already.
			blk := exportedBlock{
				Preds: []int{}, Phis: []int{}, Instrs: []int{}, Succs: []int{},
				InClosure: fn != e.fn && b != fn.Recover,
			}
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
			if v := exportNonNilArm(b); v != nil {
				id, ok := e.ids[v]
				if !ok {
					return nil, fmt.Errorf("%w: a nil check of %s, which is not in the model", errExportUnsupported, v.Name())
				}
				blk.NonNil = &id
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
	prog.Escapes = []int{}
	for _, g := range e.funcs[1:] {
		if e.escapes[g] {
			prog.Escapes = append(prog.Escapes, e.firstBlock[g])
		}
	}
	prog.OutsideInPlace = e.outsideInPlace()
	return prog, nil
}

// outsideInPlace says why the function is not one that the Lean model of Ctx
// in place reads, when it calls Event.Ctx: that model has nil events, calls
// and Phis, and an event made in a loop would need the runs of its origin
// (eventRuns), which it has not got. Empty when the function is in it, or
// has no call of Event.Ctx, whose answer is the trace of the chain.
func (e *exporter) outsideInPlace() string {
	ctxCall := false
	for _, b := range e.fn.Blocks {
		for _, in := range b.Instrs {
			call, ok := in.(*ssa.Call)
			if !ok {
				continue
			}
			if ce, ok, _ := e.catalogOf(call); ok && ce.kind == "source" && ce.recv == "event" {
				ctxCall = true
			}
		}
	}
	if !ctxCall {
		return ""
	}
	if len(e.funcs) > 1 || len(e.lits) > 0 {
		return "a func literal or a closure"
	}
	for _, op := range e.ops {
		switch op.Op {
		case "nil", "call", "phi":
		default:
			return "an instruction " + op.Op
		}
	}
	for _, b := range e.fn.Blocks {
		for _, in := range b.Instrs {
			if _, ok := in.(*ssa.Defer); ok {
				if why := e.outsideDeferred(b); why != "" {
					return why
				}
			}
		}
	}
	for _, b := range e.fn.Blocks {
		if !e.inLoop(b) {
			continue
		}
		for _, in := range b.Instrs {
			call, ok := in.(*ssa.Call)
			if !ok {
				continue
			}
			if ce, ok, _ := e.catalogOf(call); ok && ce.result == "event" && (ce.recv != "event" || !ce.same) {
				return "an event made in a loop"
			}
		}
	}
	return ""
}

// outsideDeferred says why a deferred terminator in b is not one that
// Prog.silentDeferred reads as the analyzer does: the model walks back from
// each return after b along every path, and the analyzer walks forward from
// the defer. The two agree when every path to such a return passes the
// defer once, which a defer in a loop or in a branch breaks, and when there
// is such a return. Empty when b is none of those.
func (e *exporter) outsideDeferred(b *ssa.BasicBlock) string {
	if e.inLoop(b) {
		return "a deferred terminator in a loop"
	}
	seen := map[*ssa.BasicBlock]bool{b: true}
	work, returns := []*ssa.BasicBlock{b}, 0
	for len(work) > 0 {
		x := work[len(work)-1]
		work = work[:len(work)-1]
		switch {
		case len(x.Succs) > 0:
		case !b.Dominates(x):
			return "a deferred terminator that a path to a return after it does not pass"
		default:
			returns++
		}
		for _, s := range x.Succs {
			if !seen[s] {
				seen[s] = true
				work = append(work, s)
			}
		}
	}
	if returns == 0 {
		// The model is silent on no return, and the analyzer reports it.
		return "a deferred terminator with no return after it"
	}
	return ""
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
				return fmt.Errorf("%w: variable %s that %s captures", errExportUnsupported, bound.Name(), g.Name())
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

func (e *exporter) emit(prog *exportedProgram, blk *exportedBlock, in ssa.Instruction) error {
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
			if e.passesOn(in) {
				return nil
			}
			return e.allowedForeignCall(in)
		}
		return e.emitCatalogCall(prog, blk, in, ce, e.ids[in])
	case *ssa.MakeClosure:
		blk.Instrs = append(blk.Instrs, e.ids[in])
	case *ssa.Defer:
		if _, ok := e.closureDeferred(in); ok {
			blk.Instrs = append(blk.Instrs, e.defers[in])
			return nil
		}
		ce, ok, err := e.catalogOf(in)
		if err != nil {
			return err
		}
		if !ok || ce.kind != "terminator" {
			return fmt.Errorf("%w: instruction %s", errExportUnsupported, in)
		}
		return e.emitCatalogCall(prog, blk, in, ce, e.defers[in])
	case *ssa.Go:
		// A closure started with go escapes, which Prog.escapes says.
		if mc, ok := in.Call.Value.(*ssa.MakeClosure); !ok || !e.escapes[mc.Fn.(*ssa.Function)] {
			return fmt.Errorf("%w: instruction %s", errExportUnsupported, in)
		}
	case *ssa.Phi:
		if !e.isChainType(in.Type()) {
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
			return fmt.Errorf("%w: variable made in a closure", errExportUnsupported)
		}
		if !e.offChain[in] {
			blk.Instrs = append(blk.Instrs, e.ids[in])
		}
	case *ssa.MakeSlice:
		if blk.InClosure {
			return fmt.Errorf("%w: slice made in a closure", errExportUnsupported)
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
			return fmt.Errorf("%w: store in a closure", errExportUnsupported)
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
	case *ssa.If:
		blk.Branch = e.branchOf(in)
	case *ssa.Jump, *ssa.Return, *ssa.DebugRef, *ssa.RunDefers:
	case *ssa.BinOp:
		// The counter of a loop over an int, or a nil check, which the block
		// it leads to records (exportNonNilArm).
		_, isNilCheck := exportNilCheckOf(in)
		if b, ok := in.X.Type().Underlying().(*types.Basic); !isNilCheck && (!ok || b.Info()&types.IsInteger == 0) {
			return fmt.Errorf("%w: instruction %s", errExportUnsupported, in)
		}
	default:
		return fmt.Errorf("%w: instruction %s", errExportUnsupported, in)
	}
	return nil
}

// branchOf returns what br tests, or nil for a test that the model cannot run,
// such as one of the counter of a loop.
func (e *exporter) branchOf(br *ssa.If) *exportedBranch {
	switch cond := br.Cond.(type) {
	case *ssa.Parameter:
		var k int
		if _, err := fmt.Sscanf(cond.Name(), "c%d", &k); err != nil {
			return nil
		}
		return &exportedBranch{Cond: &k}
	case *ssa.BinOp:
		if _, ok := exportNilCheckOf(cond); !ok {
			return nil
		}
		v := cond.X
		if c, ok := v.(*ssa.Const); ok && c.IsNil() {
			v = cond.Y
		}
		id, err := e.resolve(v)
		if err != nil {
			return nil
		}
		return &exportedBranch{Nil: &id, Eq: cond.Op == token.EQL}
	}
	return nil
}

// exportNilCheckOf returns the value cmp compares with nil, when cmp is v != nil
// or v == nil, in either order. v is nil itself for a variable that holds nil
// on every path, which no block records.
func exportNilCheckOf(cmp *ssa.BinOp) (ssa.Value, bool) {
	if cmp.Op != token.EQL && cmp.Op != token.NEQ {
		return nil, false
	}
	isNil := func(v ssa.Value) bool {
		c, ok := v.(*ssa.Const)
		return ok && c.IsNil()
	}
	switch {
	case isNil(cmp.X) && isNil(cmp.Y):
		return nil, true
	case isNil(cmp.Y):
		return cmp.X, true
	case isNil(cmp.X):
		return cmp.Y, true
	}
	return nil, false
}

// exportNonNilArm returns the value that b is the arm of a nil check of where
// it is not nil: b has one predecessor, which ends with a branch on a nil
// check, and b is the arm of != or the else arm of ==. It is nil for any
// other block.
func exportNonNilArm(b *ssa.BasicBlock) ssa.Value {
	if len(b.Preds) != 1 {
		return nil
	}
	pred := b.Preds[0]
	br, ok := pred.Instrs[len(pred.Instrs)-1].(*ssa.If)
	if !ok || pred.Succs[0] == pred.Succs[1] {
		return nil
	}
	cmp, ok := br.Cond.(*ssa.BinOp)
	if !ok {
		return nil
	}
	v, ok := exportNilCheckOf(cmp)
	if !ok || v == nil {
		return nil
	}
	arm := pred.Succs[0]
	if cmp.Op == token.EQL {
		arm = pred.Succs[1]
	}
	if arm != b {
		return nil
	}
	return v
}

// emitCatalogCall writes the call of zerolog in, whose op is id, into blk.
// A deferred terminator is a call where it is deferred, which reads its
// receiver there, as Prog.silentDeferred has it.
func (e *exporter) emitCatalogCall(prog *exportedProgram, blk *exportedBlock, in ssa.CallInstruction, ce exportCatalogEntry, id int) error {
	recv, err := e.receiverOf(in)
	if err != nil {
		return err
	}
	if load, ok := e.recvLoads[in]; ok {
		addr, err := e.address(in.Common().Args[0])
		if err != nil {
			return err
		}
		e.ops[load].Addr = addr
		blk.Instrs = append(blk.Instrs, load)
	}
	if ce.kind == "terminator" {
		if recv == nil {
			return fmt.Errorf("%w: terminator without a receiver", errExportUnsupported)
		}
		_, deferred := in.(*ssa.Defer)
		prog.Terms = append(prog.Terms, *recv)
		prog.TermLines = append(prog.TermLines, e.fset.Position(in.Common().Pos()).Line)
		prog.TermCalls = append(prog.TermCalls, id)
		prog.TermDeferred = append(prog.TermDeferred, deferred)
	}
	e.ops[id].Recv = recv
	e.ops[id].Fresh = e.lastArgIsFreshContext(in.Common())
	blk.Instrs = append(blk.Instrs, id)
	return nil
}

func (e *exporter) assign(in ssa.Instruction) error {
	add := func(v ssa.Value, op string) {
		e.ids[v] = len(e.ops)
		e.ops = append(e.ops, exportedOp{Op: op, Edges: []int{}})
	}
	switch in := in.(type) {
	case *ssa.MakeClosure:
		e.ids[in] = len(e.ops)
		e.ops = append(e.ops, exportedOp{Op: "mkClosure", ClosureEntry: e.firstBlock[in.Fn.(*ssa.Function)], Edges: []int{}})
	case *ssa.Defer:
		if g, ok := e.closureDeferred(in); ok {
			e.defers[in] = len(e.ops)
			e.ops = append(e.ops, exportedOp{Op: "deferFn", ClosureEntry: e.firstBlock[g], Edges: []int{}})
			return nil
		}
		ce, ok, err := e.catalogOf(in)
		if err != nil || !ok {
			return err
		}
		e.addRecvLoad(in)
		e.defers[in] = len(e.ops)
		e.ops = append(e.ops, exportedOp{Op: "call", Entry: ce.index, Edges: []int{}})
	case *ssa.Call:
		if g, ok := e.closureCalled(in); ok {
			e.ids[in] = len(e.ops)
			e.ops = append(e.ops, exportedOp{Op: "callFn", ClosureEntry: e.firstBlock[g], Edges: []int{}})
			return nil
		}
		if lit := e.literalOf(in); lit != nil {
			if *e.lits[lit] < 0 {
				*e.lits[lit] = len(e.ops)
				e.ops = append(e.ops, exportedOp{Op: "litParam", Edges: []int{}})
			}
			e.ids[in] = len(e.ops)
			e.ops = append(e.ops, exportedOp{Op: "litCall", Param: *e.lits[lit], Edges: []int{}})
			return nil
		}
		ce, ok, err := e.catalogOf(in)
		if err != nil {
			return err
		}
		if !ok {
			return nil
		}
		e.addRecvLoad(in)
		e.ids[in] = len(e.ops)
		e.ops = append(e.ops, exportedOp{Op: "call", Entry: ce.index, Edges: []int{}})
	case *ssa.Phi:
		if e.isChainType(in.Type()) {
			add(in, "phi")
		}
	case *ssa.Alloc:
		if !e.holdsChain(in.Type().(*types.Pointer).Elem()) {
			e.offChain[in] = true
			return nil
		}
		add(in, "root")
		e.ops[e.ids[in]].Known = true
	case *ssa.MakeSlice:
		if !e.holdsChain(in.Type().Underlying().(*types.Slice).Elem()) {
			return fmt.Errorf("%w: slice %s", errExportUnsupported, in.Name())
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
		if mc, ok := in.Val.(*ssa.MakeClosure); ok && e.escapes[mc.Fn.(*ssa.Function)] {
			return nil // A closure stored in a global escapes, which Prog.escapes says
		}
		if !e.isChainType(in.Val.Type()) {
			return fmt.Errorf("%w: store of %s", errExportUnsupported, in.Val.Type())
		}
		e.stores[in] = len(e.ops)
		e.ops = append(e.ops, exportedOp{Op: "store", Edges: []int{}})
	case *ssa.UnOp:
		if e.offChain[in.X] {
			return nil
		}
		if in.Op != token.MUL || !e.isChainType(in.Type()) {
			return fmt.Errorf("%w: unary %s", errExportUnsupported, in)
		}
		add(in, "load")
	}
	return nil
}

// addRecvLoad adds the load of the receiver of a method called on a variable
// in memory.
func (e *exporter) addRecvLoad(in ssa.CallInstruction) {
	c := in.Common()
	if c.StaticCallee().Signature.Recv() != nil && len(c.Args) > 0 && e.isAddress(c.Args[0]) {
		e.recvLoads[in] = len(e.ops)
		e.ops = append(e.ops, exportedOp{Op: "load", Edges: []int{}})
	}
}

func (e *exporter) isCapturingClosure(g *ssa.Function) bool {
	return len(g.Params) == 0 && g.Signature.Results().Len() == 0 && len(g.FreeVars) > 0
}

func (e *exporter) returnsItsParameter(g *ssa.Function) bool {
	if len(g.Params) != 1 || len(g.FreeVars) != 0 || len(g.Blocks) != 1 || len(g.Blocks[0].Instrs) != 1 {
		return false
	}
	ret, isRet := g.Blocks[0].Instrs[0].(*ssa.Return)
	return isRet && len(ret.Results) == 1 && ret.Results[0] == ssa.Value(g.Params[0])
}

func (e *exporter) scanLiterals() error {
	e.lits = map[*ssa.Function]*int{}
	e.closures = map[*ssa.Function]*ssa.MakeClosure{}
	e.escapes = map[*ssa.Function]bool{}
	e.nested = map[*ssa.Function]bool{}
	e.called = map[*ssa.Function]bool{}
	e.funcs = []*ssa.Function{e.fn}
	e.firstBlock = map[*ssa.Function]int{e.fn: 0}
	next := len(e.fn.Blocks)
	add := func(g *ssa.Function) {
		e.closures[g] = nil
		e.funcs = append(e.funcs, g)
		e.firstBlock[g] = next
		next += len(g.Blocks)
	}
	for _, g := range e.fn.AnonFuncs {
		if e.isCapturingClosure(g) {
			add(g)
			// A closure nested in g, one level deep, that the model has
			// (Prog.innerOk). It comes after g, which binds what it captures.
			for _, h := range g.AnonFuncs {
				if !e.isCapturingClosure(h) || len(h.AnonFuncs) > 0 {
					return fmt.Errorf("%w: func literal %s in a closure", errExportUnsupported, h.Name())
				}
				add(h)
				e.nested[h] = true
			}
			continue
		}
		if !e.returnsItsParameter(g) {
			return fmt.Errorf("%w: func literal %s is neither one that returns its parameter nor a closure", errExportUnsupported, g.Name())
		}
		id := -1
		e.lits[g] = &id
	}
	var blocks []*ssa.BasicBlock
	for _, fn := range e.funcs {
		if !e.nested[fn] {
			blocks = append(blocks, fn.Blocks...)
		}
	}
	for _, b := range blocks {
		for _, in := range b.Instrs {
			if mc, isMake := in.(*ssa.MakeClosure); isMake {
				g := mc.Fn.(*ssa.Function)
				if made, isClosure := e.closures[g]; !isClosure || made != nil {
					return fmt.Errorf("%w: closure of %s", errExportUnsupported, g.Name())
				}
				e.closures[g] = mc
				if err := e.checkRuns(mc); err != nil {
					return err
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
					return fmt.Errorf("%w: func literal %s is used but for a call", errExportUnsupported, g.Name())
				}
			}
		}
	}
	for _, g := range e.funcs[1:] {
		if e.closures[g] == nil {
			return fmt.Errorf("%w: closure %s is not made where it is written", errExportUnsupported, g.Name())
		}
	}
	return nil
}

// checkRuns reads how a closure is run where it is made: called, deferred, or
// passed on where it may run at any point after, which the tracer reads as
// one that escapes (walkEscape): started with go, passed to a call of the
// package, or stored in a global. One that is both called and deferred
// escapes too, and the model says so of it (Prog.escaping). It refuses a
// closure that is not run. One that escapes, or is deferred, reads a variable
// declared in a loop as the variable of the iteration that made it: what
// reaches where it is made, and the stores after that up to where the variable
// is made again (walkToRuns, declaredInLoop, addStoresAfter), as the model
// does (Prog.escOut, Prog.deferredOut). A closure nested in another, made in
// its body, must be only called there, only deferred there, or only passed on
// there, in the body of a closure that is only called (Prog.innerOk). One that
// is both called and deferred, or passed on and run there too, is refused, and
// so is one passed on in a body that is deferred or escapes, which the model
// does not run (Prog.madeInCalled).
func (e *exporter) checkRuns(mc *ssa.MakeClosure) error {
	calls, defers := 0, 0
	escapes := false
	for _, ref := range *mc.Referrers() {
		switch r := ref.(type) {
		case *ssa.Call:
			if r.Call.Value == ssa.Value(mc) {
				calls++
				continue
			}
			if !e.passesOn(r) {
				return fmt.Errorf("%w: closure %s is passed to a call", errExportUnsupported, mc.Fn.Name())
			}
			escapes = true
		case *ssa.Defer:
			if r.Call.Value != ssa.Value(mc) {
				return fmt.Errorf("%w: closure %s is passed to a defer", errExportUnsupported, mc.Fn.Name())
			}
			defers++
		case *ssa.Go:
			if r.Call.Value != ssa.Value(mc) {
				return fmt.Errorf("%w: closure %s is passed to a go", errExportUnsupported, mc.Fn.Name())
			}
			escapes = true
		case *ssa.Store:
			if _, global := r.Addr.(*ssa.Global); !global || r.Val != ssa.Value(mc) {
				return fmt.Errorf("%w: closure %s is stored", errExportUnsupported, mc.Fn.Name())
			}
			escapes = true
		default:
			return fmt.Errorf("%w: closure %s is used but for a call, a defer, a go or a store", errExportUnsupported, mc.Fn.Name())
		}
	}
	if calls == 0 && defers == 0 && !escapes {
		return fmt.Errorf("%w: closure %s is never run", errExportUnsupported, mc.Fn.Name())
	}
	if e.nested[mc.Fn.(*ssa.Function)] {
		switch {
		case calls > 0 && defers > 0, escapes && (calls > 0 || defers > 0):
			return fmt.Errorf("%w: nested closure %s is run in two ways", errExportUnsupported, mc.Fn.Name())
		case escapes && !e.called[mc.Parent()]:
			return fmt.Errorf("%w: nested closure %s escapes from a body that is not only called", errExportUnsupported, mc.Fn.Name())
		}
	}
	if escapes {
		e.escapes[mc.Fn.(*ssa.Function)] = true
	}
	e.called[mc.Fn.(*ssa.Function)] = calls > 0 && defers == 0 && !escapes
	return nil
}

// passesOn reports whether call is of a function of the package, which is
// given closures only: the closures escape, and the call does nothing else
// that the model has.
func (e *exporter) passesOn(call *ssa.Call) bool {
	callee := call.Call.StaticCallee()
	if callee == nil || callee.Pkg != e.fn.Pkg || callee.Signature.Results().Len() != 0 {
		return false
	}
	for _, arg := range call.Call.Args {
		mc, ok := arg.(*ssa.MakeClosure)
		if !ok {
			return false
		}
		if _, isClosure := e.closures[mc.Fn.(*ssa.Function)]; !isClosure {
			return false
		}
	}
	return true
}

// closureDeferred is the closure that d defers, when it is one of those.
func (e *exporter) closureDeferred(d *ssa.Defer) (*ssa.Function, bool) {
	mc, ok := d.Call.Value.(*ssa.MakeClosure)
	if !ok {
		return nil, false
	}
	g := mc.Fn.(*ssa.Function)
	_, isClosure := e.closures[g]
	return g, isClosure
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
func (e *exporter) catalogOf(call ssa.CallInstruction) (exportCatalogEntry, bool, error) {
	callee := call.Common().StaticCallee()
	if callee == nil {
		return exportCatalogEntry{}, false, fmt.Errorf("%w: dynamic call %s", errExportUnsupported, call)
	}
	obj, ok := callee.Object().(*types.Func)
	if !ok || obj.Pkg() == nil {
		return exportCatalogEntry{}, false, nil
	}
	var pkg string
	switch obj.Pkg().Path() {
	case "github.com/rs/zerolog":
		pkg = "zerolog"
	case "github.com/rs/zerolog/log":
		pkg = "log"
	default:
		return exportCatalogEntry{}, false, nil
	}
	recv := "none"
	if r := obj.Type().(*types.Signature).Recv(); r != nil {
		t := r.Type()
		if p, ok := t.(*types.Pointer); ok {
			t = p.Elem()
		}
		n, ok := t.(*types.Named)
		if !ok {
			return exportCatalogEntry{}, false, fmt.Errorf("%w: receiver of %s", errExportUnsupported, obj.FullName())
		}
		recv = strings.ToLower(n.Obj().Name())
	}
	ce, ok := e.catalog[exportCatalogKey{pkg, recv, obj.Name()}]
	if !ok {
		return exportCatalogEntry{}, false, fmt.Errorf("%w: %s is not in the Lean port", errExportUnsupported, obj.FullName())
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
	return fmt.Errorf("%w: call of %s", errExportUnsupported, call.Call.StaticCallee())
}

// lastArgIsFreshContext reports whether a call is given context.Background()
// or TODO(), which a Ctx call must not be given in place of the context in
// scope.
func (e *exporter) lastArgIsFreshContext(call *ssa.CallCommon) bool {
	args := call.Args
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
func (e *exporter) receiverOf(call ssa.CallInstruction) (*int, error) {
	c := call.Common()
	if c.StaticCallee().Signature.Recv() == nil {
		return nil, nil
	}
	if len(c.Args) == 0 {
		return nil, fmt.Errorf("%w: method call without a receiver", errExportUnsupported)
	}
	if load, ok := e.recvLoads[call]; ok {
		return &load, nil
	}
	id, err := e.resolve(c.Args[0])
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
			return 0, fmt.Errorf("%w: %s is not in the model", errExportUnsupported, v.Name())
		}
		return id, nil
	case *ssa.Const:
		if !v.IsNil() {
			return 0, fmt.Errorf("%w: constant %s", errExportUnsupported, v)
		}
		if id, ok := e.nilIDs[v]; ok {
			return id, nil
		}
		id := len(e.ops)
		e.nilIDs[v] = id
		e.nils = append(e.nils, id)
		e.ops = append(e.ops, exportedOp{Op: "nil", Edges: []int{}})
		return id, nil
	}
	return 0, fmt.Errorf("%w: value %s (%T)", errExportUnsupported, v.Name(), v)
}

func (e *exporter) address(v ssa.Value) (int, error) {
	switch v.(type) {
	case *ssa.Alloc, *ssa.MakeSlice, *ssa.FieldAddr, *ssa.IndexAddr, *ssa.Parameter, *ssa.FreeVar:
		if id, ok := e.ids[v]; ok {
			return id, nil
		}
	}
	return 0, fmt.Errorf("%w: address %s", errExportUnsupported, v.Name())
}

func (e *exporter) isAddress(v ssa.Value) bool {
	switch v.(type) {
	case *ssa.Alloc, *ssa.FieldAddr, *ssa.IndexAddr, *ssa.FreeVar:
		return true
	}
	return false
}

func (e *exporter) setIndex(op *exportedOp, index ssa.Value) error {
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
		if !e.inLoop(idx.Block()) {
			break
		}
		op.Ix = "many"
		return nil
	}
	return fmt.Errorf("%w: index %s", errExportUnsupported, index.Name())
}

func (e *exporter) inLoop(b *ssa.BasicBlock) bool {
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

func (e *exporter) holdsChain(t types.Type) bool {
	if e.isChainType(t) {
		return true
	}
	switch u := t.Underlying().(type) {
	case *types.Struct:
		for f := range u.Fields() {
			if e.holdsChain(f.Type()) {
				return true
			}
		}
	case *types.Array:
		return e.holdsChain(u.Elem())
	case *types.Slice:
		return e.holdsChain(u.Elem())
	}
	return false
}

func (e *exporter) isRootParam(t types.Type) bool {
	p, ok := t.(*types.Pointer)
	return ok && !e.isChainType(t) && e.holdsChain(p.Elem())
}

// isChainType reports whether t is a type of the chain: *Event, Logger,
// *Logger or Context of zerolog.
func (e *exporter) isChainType(t types.Type) bool {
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
