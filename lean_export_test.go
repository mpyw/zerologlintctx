//go:build leanmodel

package zerologlintctx_test

import (
	"fmt"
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
}

type irBlock struct {
	Preds  []int `json:"preds"`
	Phis   []int `json:"phis"`
	Instrs []int `json:"instrs"`
	Succs  []int `json:"succs"`
}

// irProgram is a function as the Lean model reads it, with the receivers
// of its terminators and where each terminator is called.
type irProgram struct {
	Ops       []irOp    `json:"ops"`
	Blocks    []irBlock `json:"blocks"`
	Terms     []int     `json:"terms"`
	TermLines []int     `json:"-"`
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
	stored map[*ssa.Alloc]*ssa.Store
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
				ids: map[ssa.Value]int{}, nilIDs: map[*ssa.Const]int{}, stored: map[*ssa.Alloc]*ssa.Store{},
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
	if err := e.scanAllocs(); err != nil {
		return nil, err
	}
	if err := e.scanLiterals(); err != nil {
		return nil, err
	}
	// Give each value of the chain an id, in the order of the blocks.
	for _, b := range e.fn.Blocks {
		for _, in := range b.Instrs {
			switch in := in.(type) {
			case *ssa.Call:
				if lit := e.literalOf(in); lit != nil {
					if *e.lits[lit] < 0 {
						*e.lits[lit] = len(e.ops)
						e.ops = append(e.ops, irOp{Op: "litParam", Edges: []int{}})
					}
					e.ids[in] = len(e.ops)
					e.ops = append(e.ops, irOp{Op: "litCall", Param: *e.lits[lit], Edges: []int{}})
					continue
				}
				ce, ok, err := e.catalogOf(in)
				if err != nil {
					return nil, err
				}
				if ok && ce.kind != "terminator" {
					e.ids[in] = len(e.ops)
					e.ops = append(e.ops, irOp{Op: "call", Entry: ce.index, Edges: []int{}})
				}
			case *ssa.Phi:
				if isChainType(in.Type()) {
					e.ids[in] = len(e.ops)
					e.ops = append(e.ops, irOp{Op: "phi", Edges: []int{}})
				}
			}
		}
	}
	// Then what each one is made of.
	prog := &irProgram{Terms: []int{}}
	for _, b := range e.fn.Blocks {
		blk := irBlock{Preds: []int{}, Phis: []int{}, Instrs: []int{}, Succs: []int{}}
		for _, p := range b.Preds {
			blk.Preds = append(blk.Preds, p.Index)
		}
		for _, s := range b.Succs {
			blk.Succs = append(blk.Succs, s.Index)
		}
		for _, in := range b.Instrs {
			switch in := in.(type) {
			case *ssa.Call:
				if lit := e.literalOf(in); lit != nil {
					arg, err := e.resolve(in.Call.Args[0])
					if err != nil {
						return nil, err
					}
					id := e.ids[in]
					e.ops[id].Arg = arg
					e.ops[*e.lits[lit]].Edges = append(e.ops[*e.lits[lit]].Edges, arg)
					blk.Instrs = append(blk.Instrs, id)
					continue
				}
				ce, ok, err := e.catalogOf(in)
				if err != nil {
					return nil, err
				}
				if !ok {
					if err := e.allowedForeignCall(in); err != nil {
						return nil, err
					}
					continue
				}
				recv, err := e.receiverOf(in)
				if err != nil {
					return nil, err
				}
				if ce.kind == "terminator" {
					if recv == nil {
						return nil, fmt.Errorf("%w: terminator without a receiver", errUnsupported)
					}
					prog.Terms = append(prog.Terms, *recv)
					prog.TermLines = append(prog.TermLines, e.fset.Position(in.Common().Pos()).Line)
					continue
				}
				id := e.ids[in]
				e.ops[id].Recv = recv
				e.ops[id].Fresh = e.lastArgIsFreshContext(in)
				blk.Instrs = append(blk.Instrs, id)
			case *ssa.Phi:
				if !isChainType(in.Type()) {
					continue
				}
				id := e.ids[in]
				for _, edge := range in.Edges {
					c, err := e.resolve(edge)
					if err != nil {
						return nil, err
					}
					e.ops[id].Edges = append(e.ops[id].Edges, c)
				}
				blk.Phis = append(blk.Phis, id)
			case *ssa.Alloc, *ssa.Store, *ssa.If, *ssa.Jump, *ssa.Return, *ssa.DebugRef:
			case *ssa.BinOp:
				// The counter of a loop over an int.
				if b, ok := in.X.Type().Underlying().(*types.Basic); !ok || b.Info()&types.IsInteger == 0 {
					return nil, fmt.Errorf("%w: instruction %s", errUnsupported, in)
				}
			case *ssa.UnOp:
				if _, err := e.resolveLoad(in); err != nil {
					return nil, fmt.Errorf("%w: %s", errUnsupported, in)
				}
			default:
				return nil, fmt.Errorf("%w: instruction %s", errUnsupported, in)
			}
		}
		prog.Blocks = append(prog.Blocks, blk)
	}
	// A nil constant is defined at the top of the entry block: it is not an
	// instruction in go/ssa.
	if len(prog.Blocks) > 0 {
		prog.Blocks[0].Instrs = append(append([]int{}, e.nils...), prog.Blocks[0].Instrs...)
	}
	prog.Ops = e.ops
	return prog, nil
}

// scanAllocs finds the variable that a function stores a Logger in, once, and
// reads from. The tracer reads what the store that reaches a use left in it,
// and the model has no memory, so the address stands for what is stored,
// which holds when the store is the only one and comes before every use.
func (e *exporter) scanAllocs() error {
	for _, b := range e.fn.Blocks {
		for _, in := range b.Instrs {
			if a, ok := in.(*ssa.Alloc); ok {
				for _, ref := range *a.Referrers() {
					st, ok := ref.(*ssa.Store)
					if !ok || st.Addr != ssa.Value(a) {
						continue
					}
					if e.stored[a] != nil {
						return fmt.Errorf("%w: %s is stored twice", errUnsupported, a.Name())
					}
					e.stored[a] = st
				}
				st := e.stored[a]
				if st == nil {
					return fmt.Errorf("%w: %s is never stored", errUnsupported, a.Name())
				}
				for _, ref := range *a.Referrers() {
					if ref == ssa.Instruction(st) {
						continue
					}
					if !comesBefore(st, ref) {
						return fmt.Errorf("%w: %s is used before it is stored", errUnsupported, a.Name())
					}
				}
			}
		}
	}
	return nil
}

// scanLiterals finds the func literals of the function, which must each
// return the one parameter they have, and which nothing but a call uses: so
// that the arguments of their calls are the arguments the tracer reads for it
// (see Closures.CallsOf).
func (e *exporter) scanLiterals() error {
	e.lits = map[*ssa.Function]*int{}
	for _, g := range e.fn.AnonFuncs {
		ok := len(g.Params) == 1 && len(g.FreeVars) == 0 && len(g.Blocks) == 1 && len(g.Blocks[0].Instrs) == 1
		if ok {
			ret, isRet := g.Blocks[0].Instrs[0].(*ssa.Return)
			ok = isRet && len(ret.Results) == 1 && ret.Results[0] == ssa.Value(g.Params[0])
		}
		if !ok {
			return fmt.Errorf("%w: func literal %s is not one that returns its parameter", errUnsupported, g.Name())
		}
		id := -1
		e.lits[g] = &id
	}
	for _, b := range e.fn.Blocks {
		for _, in := range b.Instrs {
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

// comesBefore reports whether a runs before every run of b: it is in a block
// that dominates b's, and earlier in it when it is the same one.
func comesBefore(a, b ssa.Instruction) bool {
	if a.Block() == b.Block() {
		for _, in := range a.Block().Instrs {
			if in == a {
				return true
			}
			if in == b {
				return false
			}
		}
		return false
	}
	return a.Block().Dominates(b.Block())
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
	id, err := e.resolve(call.Call.Args[0])
	if err != nil {
		return nil, err
	}
	return &id, nil
}

// resolve gives the id of a value of the chain, which is what the model has
// of it: an instruction, a Phi, a nil constant, or what a variable that is
// stored once holds.
func (e *exporter) resolve(v ssa.Value) (int, error) {
	switch v := v.(type) {
	case *ssa.Call, *ssa.Phi:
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
	case *ssa.Alloc:
		st := e.stored[v]
		if st == nil {
			return 0, fmt.Errorf("%w: %s", errUnsupported, v.Name())
		}
		return e.resolve(st.Val)
	case *ssa.UnOp:
		return e.resolveLoad(v)
	}
	return 0, fmt.Errorf("%w: value %s (%T)", errUnsupported, v.Name(), v)
}

// resolveLoad gives the id of what a load of a variable that is stored once
// reads.
func (e *exporter) resolveLoad(u *ssa.UnOp) (int, error) {
	if u.Op != token.MUL {
		return 0, fmt.Errorf("%w: unary %s", errUnsupported, u)
	}
	a, ok := u.X.(*ssa.Alloc)
	if !ok {
		return 0, fmt.Errorf("%w: load of %s", errUnsupported, u.X.Name())
	}
	return e.resolve(a)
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
