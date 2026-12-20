package abstract

import (
	"fmt"
	"go/types"
	"math/bits"
	"sort"
	"strconv"

	"golang.org/x/tools/go/analysis/passes/buildssa"
	"golang.org/x/tools/go/ssa"

	"github.com/mpyw/zerologlintctx/internal/abstract/domain"
)

// fixpointEngine is one package's analysis: the abstract objects, the entry
// state and summary of each function, and the findings of the last
// analysis of each function.
//
//declscope:shared // the engine the other stages run on
type fixpointEngine struct {
	domain.Table

	entries          map[*ssa.Function]*domain.State
	summaries        map[*ssa.Function]*functionSummary
	findings         map[*ssa.Function]map[ssa.Instruction]checkFinding
	callEdges        map[*ssa.Function]map[*ssa.Function]bool
	closureCreations map[int]*domain.State // join of creation states, for a literal never called
	escaped          map[int]bool
	deferredSeen     map[ssa.Instruction]*summaryDeferredSeen
	deferredJudged   map[ssa.Instruction]bool
	extraFindings    map[*ssa.Function]map[ssa.Instruction]checkFinding
	dirty            bool // an entry state grew during this round
	// makerVersions counts, per function, the literals made in
	// it that have escaped since it was last analyzed: its
	// returns join their entries, so it is re-analyzed then.
	//
	//declscope:private
	makerVersions map[*ssa.Function]int
	// cellsByObj is every cell ever materialized, by object, so
	// a summary load or a havoc reads one object's cells rather
	// than scanning the state.
	cellsByObj map[int][]domain.Cell
	//
	//declscope:private
	cellSeen map[domain.Cell]bool
	// globals is the flow-insensitive join of the global cells
	// and of the provenance of what they hold, joined into
	// every entry state. globalsJoined is its cells joined with
	// their initial values, as an entry reads them, rebuilt when
	// globalsStale; globalsVersion counts the rebuilds, and
	// entryGlobalsVersions the version each entry has joined,
	// so an entry is not rejoined with globals it already holds
	// every round.
	globals *domain.State
	//
	//declscope:private
	globalsJoined map[domain.Cell]domain.Value
	//
	//declscope:private
	globalsStale bool
	//
	//declscope:private
	globalsVersion int
	//
	//declscope:private
	entryGlobalsVersions map[*ssa.Function]int
	// writtenCells is every cell a function has written, kept
	// through cell pruning so its summary exit still holds them.
	writtenCells map[*ssa.Function]map[domain.Cell]bool
	// rounds is the current summary round; entryWeakIDs the weak
	// layers already joined into each entry state; unknownValues
	// caches the generic unknown value by type. entryVersions
	// counts entry-state growth, for deciding what to re-analyze
	// without cloning and joining the entry to ask.
	//
	//declscope:private
	rounds        int
	entryVersions map[*ssa.Function]int
	// maxRoundsCap overrides the round cap in tests; zero is the
	// default.
	maxRoundsCap int
	entryWeakIDs map[*ssa.Function]map[int64]bool
	// capped is whether the round cap fired; check.go then
	// reports every terminator.
	//
	//declscope:private
	capped bool

	//declscope:private
	funcs map[*ssa.Function]bool
	//declscope:private
	funcList []*ssa.Function
	//declscope:private
	infos map[*ssa.Function]*fixpointFuncInfo
	// analyzedEntryVersions is the entry version each function
	// was last analyzed with; a function whose entry is
	// unchanged and that no changed summary reaches is not
	// re-analyzed.
	//
	//declscope:private
	analyzedEntryVersions map[*ssa.Function]int
	//
	// summaryVersions counts summary changes per function, and
	// analyzedSummaryVersions the versions a function applied at
	// its last analysis.
	//
	//declscope:private
	summaryVersions map[*ssa.Function]int
	//
	//declscope:private
	analyzedSummaryVersions map[*ssa.Function]map[*ssa.Function]int
	//
	//declscope:private
	analyzedEscapedVersion map[*ssa.Function]int
	// identityAncestors caches transferIdentityAncestors by value.
	identityAncestors map[ssa.Value]map[ssa.Value]bool
	// identityCache memoizes transferMustIdentity by value: a
	// chain of Phis each holding the previous one is otherwise
	// exponential in the length of the chain.
	identityCache map[ssa.Value]string
	// bindingIdentities is the derivation identity of the value
	// each free variable captures, recorded where the closure is
	// made: a captured holder is the holder the maker held, so a
	// must-write fact guarded by it inside the literal is the
	// fact the maker reads after the call. A free variable made
	// with two identities is ambiguous and keeps its own.
	bindingIdentities map[*ssa.FreeVar]string
	bindingAmbiguous  map[*ssa.FreeVar]bool
}

// fixpointCapped reports whether a cap fired: the round cap or
// the object cap.
//
//declscope:shared // the engine the other stages run on
func (e *fixpointEngine) fixpointCapped() bool {
	return e.capped || e.Capped
}

// fixpointStats is the size of the analysis, for the debug log:
// functions analyzed, objects made, summary rounds, and whether
// a cap fired.
//
//declscope:shared // the engine the other stages run on
func (e *fixpointEngine) fixpointStats() (funcs, objects, rounds int, capped bool) {
	return len(e.funcList), len(e.Objects), e.rounds, e.fixpointCapped()
}

//declscope:shared // the engine the other stages run on
func newFixpointEngine() *fixpointEngine {
	return &fixpointEngine{
		Table:                   domain.NewTable(),
		funcs:                   make(map[*ssa.Function]bool),
		entries:                 make(map[*ssa.Function]*domain.State),
		summaries:               make(map[*ssa.Function]*functionSummary),
		findings:                make(map[*ssa.Function]map[ssa.Instruction]checkFinding),
		infos:                   make(map[*ssa.Function]*fixpointFuncInfo),
		callEdges:               make(map[*ssa.Function]map[*ssa.Function]bool),
		closureCreations:        make(map[int]*domain.State),
		escaped:                 make(map[int]bool),
		deferredSeen:            make(map[ssa.Instruction]*summaryDeferredSeen),
		deferredJudged:          make(map[ssa.Instruction]bool),
		extraFindings:           make(map[*ssa.Function]map[ssa.Instruction]checkFinding),
		analyzedEntryVersions:   make(map[*ssa.Function]int),
		entryVersions:           make(map[*ssa.Function]int),
		makerVersions:           make(map[*ssa.Function]int),
		cellsByObj:              make(map[int][]domain.Cell),
		cellSeen:                make(map[domain.Cell]bool),
		globals:                 domain.NewState(),
		globalsStale:            true,
		entryGlobalsVersions:    make(map[*ssa.Function]int),
		summaryVersions:         make(map[*ssa.Function]int),
		analyzedSummaryVersions: make(map[*ssa.Function]map[*ssa.Function]int),
		analyzedEscapedVersion:  make(map[*ssa.Function]int),
		entryWeakIDs:            make(map[*ssa.Function]map[int64]bool),
		writtenCells:            make(map[*ssa.Function]map[domain.Cell]bool),
		identityCache:           make(map[ssa.Value]string),
		bindingIdentities:       make(map[*ssa.FreeVar]string),
		bindingAmbiguous:        make(map[*ssa.FreeVar]bool),
	}
}

// fixpointRelease drops the states of a finished analysis: the
// findings, the call edges and whether the cap fired are all the
// reporting reads, and the entry and summary states of a package
// are its memory. The driver holds a package's pass while its
// dependents load, so keeping them is keeping every package
// analyzed so far.
//
//declscope:shared // the engine the other stages run on
func (e *fixpointEngine) fixpointRelease() {
	e.Objects = nil
	e.CellTypes = nil
	e.entries = nil
	e.summaries = nil
	e.closureCreations = nil
	e.deferredSeen = nil
	e.globals = nil
	e.globalsJoined = nil
	e.entryGlobalsVersions = nil
	e.writtenCells = nil
	e.cellsByObj = nil
	e.cellSeen = nil
	e.identityCache = nil
	e.bindingIdentities = nil
	e.bindingAmbiguous = nil
	e.identityAncestors = nil
	e.infos = nil
	e.ObjByKey = nil
}

// analyze runs the fixpoint over the functions reachable from
// roots, the functions with a context in scope, plus init: a
// declared function enters when a reachable function calls it or
// takes its value, and its entry is the join of its calls and,
// when it escapes, of an unknown caller. Summaries and entry
// states grow until a round changes nothing.
//
//declscope:shared // the engine the other stages run on
func (e *fixpointEngine) analyze(info *buildssa.SSA, roots map[*ssa.Function]bool) {
	if info.Pkg != nil {
		if init := info.Pkg.Func("init"); init != nil && len(init.Blocks) > 0 {
			e.ensureFunc(init)
			e.summarySeedUnknown(init, domain.NewState())
		}
	}
	rootList := make([]*ssa.Function, 0, len(roots))
	for fn := range roots {
		rootList = append(rootList, fn)
	}
	sort.Slice(rootList, func(i, j int) bool { return rootList[i].Pos() < rootList[j].Pos() })
	for _, fn := range rootList {
		e.ensureFunc(fn)
		if fn.Parent() == nil {
			e.summarySeedUnknown(fn, domain.NewState())
		}
	}
	maxRounds := 100
	if e.maxRoundsCap > 0 {
		maxRounds = e.maxRoundsCap
	}
	for {
		for e.rounds = 0; e.rounds < maxRounds; e.rounds++ {
			e.dirty = false
			// funcList grows as closures and wrappers are found.
			for i := 0; i < len(e.funcList); i++ {
				fn := e.funcList[i]
				if version, ok := e.analyzedEntryVersions[fn]; ok &&
					version == e.entryVersions[fn] &&
					e.analyzedEscapedVersion[fn] == e.makerVersions[fn] {
					entry := e.entries[fn]
					if entry == nil || entry.Bottom || len(fn.Blocks) == 0 {
						continue
					}
					stale := false
					for callee, applied := range e.analyzedSummaryVersions[fn] {
						if e.summaryVersions[callee] != applied {
							stale = true
							break
						}
					}
					if !stale {
						continue
					}
				}
				// The versions analyzed are those at the start:
				// an entry that grows during the analysis, as a
				// recursive call joins it, is analyzed next round.
				entryVersion := e.entryVersions[fn]
				if e.analyzeFunction(fn) {
					e.dirty = true
					e.summaryVersions[fn]++
				}
				e.analyzedEntryVersions[fn] = entryVersion
			}
			if e.joinGlobalsIntoEntries() {
				e.dirty = true
			}
			if !e.dirty {
				break
			}
		}
		if e.rounds >= maxRounds {
			e.capped = true
			return
		}
		if !e.seedUnreached() {
			return
		}
	}
}

// seedUnreached seeds what the fixpoint never reached: a func
// literal that was made but never called or escaped is judged as
// an unknown caller would call it, from its creation state, and a
// deferred call in a function that never returns still runs, on
// the panic path. It reports whether anything was seeded.
func (e *fixpointEngine) seedUnreached() bool {
	seeded := false
	// A literal the SSA builder eliminated as dead — assigned
	// and never called — has no creation to seed from: seed it
	// as an unknown caller would call it.
	for _, fn := range e.funcList {
		if fn.Parent() == nil {
			continue
		}
		if entry, ok := e.entries[fn]; ok && entry != nil && !entry.Bottom {
			continue
		}
		made := false
		for obj := range e.closureCreations {
			if e.Objects[obj].Fn == fn {
				made = true
				break
			}
		}
		if made {
			continue
		}
		e.recordCallEdge(fn.Parent(), fn)
		if e.summarySeedUnknown(fn, domain.NewState()) {
			seeded = true
		}
	}
	for obj, creation := range e.closureCreations {
		fn := e.Objects[obj].Fn
		if fn == nil || e.escaped[obj] {
			continue
		}
		if entry, ok := e.entries[fn]; ok && entry != nil && !entry.Bottom &&
			fn.Synthetic == "" {
			// A literal with an entry from its calls is
			// judged there. A synthetic wrapper's calls are
			// taken by the wrapper plan, so its entry is
			// only these creations, joined over every
			// binding it was made with.
			continue
		}
		// The bindings are the captured values at creation.
		st := creation.Clone()
		for i, free := range fn.FreeVars {
			cell := domain.Cell{Obj: obj, Path: "bind" + strconv.Itoa(i)}
			if val, ok := st.Cells[cell]; ok {
				st.Vals[free] = val.Clone()
			}
		}
		if e.summarySeedUnknown(fn, st) {
			seeded = true
		}
	}
	for instr, seen := range e.deferredSeen {
		if e.deferredJudged[instr] {
			continue
		}
		e.deferredJudged[instr] = true
		ctx := &fixpointContext{e: e, fn: seen.fn, findings: make(map[ssa.Instruction]checkFinding), writes: newFixpointWriteSet()}
		st := seen.state.Clone()
		ctx.deferredInstr = instr
		ctx.transferApplyDeferredAction(st, seen.action.Clone().(*deferredSummaryAction))
		// A deferred terminator is judged in the state at the
		// defer statement; a deferred literal is seeded by the
		// application above and judged in its own analysis.
		for _, f := range ctx.findings {
			if e.extraFindings[seen.fn] == nil {
				e.extraFindings[seen.fn] = make(map[ssa.Instruction]checkFinding)
			}
			if cur, ok := e.extraFindings[seen.fn][instr]; ok {
				f.report = f.report || cur.report
			}
			e.extraFindings[seen.fn][instr] = f
		}
		seeded = true
	}
	return seeded
}

// recordCallEdge records that caller may call callee, for deciding
// which findings a context in scope reaches.
//
//declscope:shared // the engine the other stages run on
func (e *fixpointEngine) recordCallEdge(caller, callee *ssa.Function) {
	if caller == nil || callee == nil {
		return
	}
	if e.callEdges[caller] == nil {
		e.callEdges[caller] = make(map[*ssa.Function]bool)
	}
	e.callEdges[caller][callee] = true
}

//declscope:shared // the engine the other stages run on
func (e *fixpointEngine) ensureFunc(fn *ssa.Function) {
	if fn == nil || len(fn.Blocks) == 0 || e.funcs[fn] {
		return
	}
	e.funcs[fn] = true
	e.funcList = append(e.funcList, fn)
	for _, anon := range fn.AnonFuncs {
		e.ensureFunc(anon)
	}
}

// registerCell records cell in the per-object registry, once.
//
//declscope:shared // the engine the other stages run on
func (e *fixpointEngine) registerCell(cell domain.Cell) {
	if e.cellSeen[cell] {
		return
	}
	e.cellSeen[cell] = true
	e.cellsByObj[cell.Obj] = append(e.cellsByObj[cell.Obj], cell)
}

// recordCellType records the type of cell. The initial value of
// a global cell is read from its type where the globals join an
// entry, so a type recorded for one makes that join stale.
//
//declscope:shared // the engine the other stages run on
func (e *fixpointEngine) recordCellType(cell domain.Cell, typ types.Type) {
	if e.CellTypes[cell] == typ {
		return
	}
	e.CellTypes[cell] = typ
	if e.Objects[cell.Obj].Global {
		e.globalsStale = true
	}
}

// markEscaped records that the literal obj escapes: the function
// that made it is re-analyzed, so its returns join the literal's
// entry.
//
//declscope:shared // the engine the other stages run on
func (e *fixpointEngine) markEscaped(obj int) {
	if e.escaped[obj] {
		return
	}
	e.escaped[obj] = true
	if maker := e.Objects[obj].SiteFn; maker != nil {
		e.makerVersions[maker]++
	}
}

// globalsJoinedCells is the global cells joined with their
// initial values, as an entry reads them: what another package
// stored there is part of what a load reads. It is rebuilt when
// the global state grew or a global cell's type was recorded,
// and the version counts the rebuilds.
//
//declscope:shared // the engine the other stages run on
func (e *fixpointEngine) globalsJoinedCells() map[domain.Cell]domain.Value {
	if !e.globalsStale {
		return e.globalsJoined
	}
	e.globalsStale = false
	e.globalsVersion++
	joined := make(map[domain.Cell]domain.Value, len(e.globals.Cells))
	for cell, val := range e.globals.Cells {
		v := val.Clone()
		v.JoinInto(e.InitialCellValue(cell))
		joined[cell] = v
	}
	e.globalsJoined = joined
	return joined
}

// joinGlobalsIntoEntries joins the global state into every entry
// state, and reports whether any entry grew. An entry that has
// joined the current globals is not joined again: entry states
// only grow, and joining the same globals into a grown entry
// changes nothing the first join did not.
func (e *fixpointEngine) joinGlobalsIntoEntries() bool {
	if len(e.globals.Cells) == 0 && len(e.globals.Prov) == 0 {
		return false
	}
	call := &domain.State{
		Cells:      e.globalsJoinedCells(),
		Prov:       e.globals.Prov,
		Concurrent: e.globals.Concurrent,
	}
	changed := false
	for fn, entry := range e.entries {
		if entry == nil || entry.Bottom {
			continue
		}
		if e.entryGlobalsVersions[fn] == e.globalsVersion {
			continue
		}
		e.entryGlobalsVersions[fn] = e.globalsVersion
		if entry.JoinIntoMust(&e.Table, call, false, false) {
			e.entryVersions[fn]++
			changed = true
		}
	}
	return changed
}

// contributeGlobals joins what a function's returns hold in
// global cells, and the provenance of what those cells hold,
// into the global state.
func (e *fixpointEngine) contributeGlobals(returnStates []*domain.State) {
	for _, ret := range returnStates {
		for cell, val := range ret.Cells {
			if !e.Objects[cell.Obj].Global {
				continue
			}
			if cur, ok := e.globals.Cells[cell]; ok {
				joined := cur.Clone()
				if joined.JoinInto(val) {
					e.globals.Cells[cell] = joined
					e.globalsStale = true
				}
			} else {
				e.globals.Cells[cell] = val.Clone()
				e.globalsStale = true
			}
			var addProv func(v domain.Value)
			addProv = func(v domain.Value) {
				for _, t := range v.Points.Tokens {
					if t >= 0 {
						if prov, ok := ret.Prov[int(t)]; ok && e.globals.Prov[int(t)]|prov != e.globals.Prov[int(t)] {
							e.globals.Prov[int(t)] |= prov
							e.globalsStale = true
						}
					}
				}
				for _, f := range v.Fields {
					addProv(*f)
				}
			}
			addProv(val)
		}
		for obj := range ret.Concurrent {
			if e.Objects[obj].Global && !e.globals.Concurrent[obj] {
				e.globals.Concurrent[obj] = true
				e.globalsStale = true
			}
		}
	}
}

// funcObj is the token of a declared function used as a value.
//
//declscope:shared // the engine the other stages run on
func (e *fixpointEngine) funcObj(fn *ssa.Function) int {
	e.ensureFunc(fn)
	return e.NewObj(fmt.Sprintf("func:%p", fn), domain.Object{
		Kind: domain.ObjectFunc, Typ: fn.Type(), Fn: fn, SiteFn: fn.Parent(),
		DefaultProv: domain.ProvNone,
	})
}

// closureObj is the token a MakeClosure instruction makes.
//
//declscope:shared // the engine the other stages run on
func (e *fixpointEngine) closureObj(instr ssa.Instruction, fn *ssa.Function, loop bool) int {
	e.ensureFunc(fn)
	return e.NewObj(domain.SiteKey(instr), domain.Object{
		Kind: domain.ObjectFunc, Typ: fn.Type(), Fn: fn, SiteFn: instr.Parent(), Loop: loop,
		DefaultProv: domain.ProvNone,
	})
}

// fixpointFuncInfo is what is known of a function's control flow: which
// blocks are in a loop, and which values die where. The live sets
// themselves are bitsets over the function's values, kept only
// while the dead lists are derived from them: a map per block
// and per instruction, kept for every function of a package, is
// more memory than the states it prunes.
type fixpointFuncInfo struct {
	//declscope:shared // the engine the other stages run on
	loopBlock []bool
	// deadAtEntry is the values to prune from the state at a
	// block's entry: live at the end of a predecessor, or a
	// parameter or free variable at the entry and recover
	// blocks, and not live into the block.
	//
	//declscope:shared // the engine the other stages run on
	deadAtEntry [][]ssa.Value
	// deadBefore is the values to prune from the state before
	// each instruction: live before the previous instruction, or
	// defined by it or by a Phi of the block, and not live before
	// this one. Pruning by the live-before set instead walks
	// every value of the state at every instruction.
	//
	//declscope:shared // the engine the other stages run on
	deadBefore map[ssa.Instruction][]ssa.Value
}

func (e *fixpointEngine) infoOf(fn *ssa.Function) *fixpointFuncInfo {
	if info, ok := e.infos[fn]; ok {
		return info
	}
	info := &fixpointFuncInfo{
		loopBlock:   fixpointLoopBlocks(fn),
		deadAtEntry: make([][]ssa.Value, len(fn.Blocks)),
		deadBefore:  make(map[ssa.Instruction][]ssa.Value),
	}
	valueIndex := make(map[ssa.Value]int)
	index := func(v ssa.Value) {
		if v != nil {
			if _, ok := valueIndex[v]; !ok {
				valueIndex[v] = len(valueIndex)
			}
		}
	}
	for _, param := range fn.Params {
		index(param)
	}
	for _, free := range fn.FreeVars {
		index(free)
	}
	for _, b := range fn.Blocks {
		for _, instr := range b.Instrs {
			if v, isValue := instr.(ssa.Value); isValue {
				index(v)
			}
			for _, op := range instr.Operands(nil) {
				index(*op)
			}
		}
	}
	words := (len(valueIndex) + 63) / 64
	set := func(bits []uint64, v ssa.Value) {
		if i, ok := valueIndex[v]; ok {
			bits[i/64] |= 1 << uint(i%64)
		}
	}
	clear := func(bits []uint64, v ssa.Value) {
		if i, ok := valueIndex[v]; ok {
			bits[i/64] &^= 1 << uint(i%64)
		}
	}
	liveIn := make([][]uint64, len(fn.Blocks))
	for i := range liveIn {
		liveIn[i] = make([]uint64, words)
	}
	// liveOut is the set live at the end of b: the live-in of its
	// successors, with a Phi operand used at the end of the
	// predecessor it comes from.
	liveOut := func(b *ssa.BasicBlock) []uint64 {
		live := make([]uint64, words)
		for _, succ := range b.Succs {
			for i, w := range liveIn[succ.Index] {
				live[i] |= w
			}
			for _, instr := range succ.Instrs {
				phi, isPhi := instr.(*ssa.Phi)
				if !isPhi {
					break
				}
				clear(live, phi)
				for j, pred := range succ.Preds {
					if pred == b && j < len(phi.Edges) {
						set(live, phi.Edges[j])
					}
				}
			}
		}
		return live
	}
	// Liveness, backwards to a fixpoint. The parameters and free
	// variables are defined at entry, and are live into the entry
	// block when they are used: the entry state holds them there.
	for changed := true; changed; {
		changed = false
		for i := len(fn.Blocks) - 1; i >= 0; i-- {
			b := fn.Blocks[i]
			live := liveOut(b)
			for j := len(b.Instrs) - 1; j >= 0; j-- {
				instr := b.Instrs[j]
				if v, isValue := instr.(ssa.Value); isValue {
					clear(live, v)
				}
				for _, op := range instr.Operands(nil) {
					set(live, *op)
				}
			}
			for w := range live {
				if live[w] != liveIn[i][w] {
					changed = true
				}
			}
			liveIn[i] = live
		}
	}
	// Live-before sets, kept only as the dead-before lists the
	// transfer prunes by: the state at an instruction holds the
	// values live before the previous one and the value it
	// defined, so what dies between the two is what to delete.
	values := make([]ssa.Value, len(valueIndex))
	for v, i := range valueIndex {
		values[i] = v
	}
	for _, b := range fn.Blocks {
		live := liveOut(b)
		befores := make([][]uint64, len(b.Instrs))
		for j := len(b.Instrs) - 1; j >= 0; j-- {
			instr := b.Instrs[j]
			before := make([]uint64, words)
			copy(before, live)
			if v, isValue := instr.(ssa.Value); isValue {
				clear(before, v)
			}
			for _, op := range instr.Operands(nil) {
				set(before, *op)
			}
			befores[j] = before
			live = before
		}
		// Before the first instruction the state holds what is
		// live into the block and what its Phis defined.
		prev := make([]uint64, words)
		copy(prev, liveIn[b.Index])
		for _, instr := range b.Instrs {
			phi, isPhi := instr.(*ssa.Phi)
			if !isPhi {
				break
			}
			set(prev, phi)
		}
		for j, instr := range b.Instrs {
			if _, isPhi := instr.(*ssa.Phi); isPhi {
				continue
			}
			before := befores[j]
			var dead []ssa.Value
			for w := range prev {
				for died := prev[w] &^ before[w]; died != 0; died &= died - 1 {
					dead = append(dead, values[w*64+bits.TrailingZeros64(died)])
				}
			}
			if dead != nil {
				info.deadBefore[instr] = dead
			}
			copy(prev, before)
			if v, isValue := instr.(ssa.Value); isValue {
				set(prev, v)
			}
		}
	}
	// The values that die at a block's entry: what a predecessor
	// held at its terminator, and at the entry and recover
	// blocks what the entry state holds, that is not live into
	// the block. The state at the entry holds no other values:
	// an edge state is pruned to what is live before its
	// terminator, and the entry state holds the parameters and
	// free variables.
	for _, b := range fn.Blocks {
		candidates := make([]uint64, words)
		for _, pred := range b.Preds {
			for i, w := range liveOut(pred) {
				candidates[i] |= w
			}
			if n := len(pred.Instrs); n > 0 {
				for _, op := range pred.Instrs[n-1].Operands(nil) {
					set(candidates, *op)
				}
			}
		}
		if b.Index == 0 || b == fn.Recover {
			for _, param := range fn.Params {
				set(candidates, param)
			}
			for _, free := range fn.FreeVars {
				set(candidates, free)
			}
		}
		var dead []ssa.Value
		for w := range candidates {
			for died := candidates[w] &^ liveIn[b.Index][w]; died != 0; died &= died - 1 {
				dead = append(dead, values[w*64+bits.TrailingZeros64(died)])
			}
		}
		info.deadAtEntry[b.Index] = dead
	}
	e.infos[fn] = info
	return info
}

// fixpointLoopBlocks marks the blocks that are in a cycle of the CFG.
func fixpointLoopBlocks(fn *ssa.Function) []bool {
	loop := make([]bool, len(fn.Blocks))
	// Tarjan's algorithm: a strongly connected component of more
	// than one block, or a block with an edge to itself, is a loop.
	index := make([]int, len(fn.Blocks))
	low := make([]int, len(fn.Blocks))
	onStack := make([]bool, len(fn.Blocks))
	for i := range index {
		index[i] = -1
	}
	var stack []*ssa.BasicBlock
	counter := 0
	var visit func(b *ssa.BasicBlock)
	visit = func(b *ssa.BasicBlock) {
		index[b.Index], low[b.Index] = counter, counter
		counter++
		stack = append(stack, b)
		onStack[b.Index] = true
		for _, succ := range b.Succs {
			if index[succ.Index] < 0 {
				visit(succ)
				low[b.Index] = min(low[b.Index], low[succ.Index])
			} else if onStack[succ.Index] {
				low[b.Index] = min(low[b.Index], index[succ.Index])
			}
		}
		if low[b.Index] == index[b.Index] {
			var comp []*ssa.BasicBlock
			for {
				w := stack[len(stack)-1]
				stack = stack[:len(stack)-1]
				onStack[w.Index] = false
				comp = append(comp, w)
				if w == b {
					break
				}
			}
			if len(comp) > 1 {
				for _, w := range comp {
					loop[w.Index] = true
				}
			} else {
				for _, succ := range b.Succs {
					if succ == b {
						loop[b.Index] = true
					}
				}
			}
		}
	}
	for _, b := range fn.Blocks {
		if index[b.Index] < 0 {
			visit(b)
		}
	}
	return loop
}

// fixpointWeakCellWrite is one weak cell write, by key and
// writer: a summary's exit weak layer holds only the weak
// writes its function made, and the write set of a block names
// them flat, so recording one allocates no map per key.
type fixpointWeakCellWrite struct {
	key    domain.WeakKey
	writer int
}

// fixpointWeakProvWrite is fixpointWeakCellWrite for provenance.
type fixpointWeakProvWrite struct {
	typeKey string
	writer  int
}

// fixpointWriteSet is the cells and provenances a block writes.
// Its maps are made by the first write recorded in each: a write
// set is made per block transfer, and most blocks write little.
type fixpointWriteSet struct {
	cells     map[domain.Cell]bool
	prov      map[int]bool
	weakCells map[fixpointWeakCellWrite]bool
	weakProv  map[fixpointWeakProvWrite]bool
}

//declscope:shared(test) // transfer_memory_test.go builds a context by it
func newFixpointWriteSet() *fixpointWriteSet {
	return &fixpointWriteSet{}
}

// recordCell records a cell write of the block.
//
//declscope:shared // the engine the other stages run on
func (w *fixpointWriteSet) recordCell(cell domain.Cell) {
	if w.cells == nil {
		w.cells = make(map[domain.Cell]bool)
	}
	w.cells[cell] = true
}

// recordProv records a provenance write of the block.
//
//declscope:shared // the engine the other stages run on
func (w *fixpointWriteSet) recordProv(obj int) {
	if w.prov == nil {
		w.prov = make(map[int]bool)
	}
	w.prov[obj] = true
}

// recordWeakCell records a weak cell write of the block.
//
//declscope:shared // the engine the other stages run on
func (w *fixpointWriteSet) recordWeakCell(key domain.WeakKey, writer int) {
	if w.weakCells == nil {
		w.weakCells = make(map[fixpointWeakCellWrite]bool)
	}
	w.weakCells[fixpointWeakCellWrite{key, writer}] = true
}

// recordWeakProv records a weak provenance write of the block.
//
//declscope:shared // the engine the other stages run on
func (w *fixpointWriteSet) recordWeakProv(typeKey string, writer int) {
	if w.weakProv == nil {
		w.weakProv = make(map[fixpointWeakProvWrite]bool)
	}
	w.weakProv[fixpointWeakProvWrite{typeKey, writer}] = true
}

// fixpointContext is the context of analyzing one function in one round.
//
//declscope:shared // the engine the other stages run on
type fixpointContext struct {
	e        *fixpointEngine
	fn       *ssa.Function
	info     *fixpointFuncInfo
	block    *ssa.BasicBlock
	writes   *fixpointWriteSet // writes of the block being transferred
	findings map[ssa.Instruction]checkFinding
	// appliedSummaries is the summaries this analysis applied.
	appliedSummaries map[*ssa.Function]bool

	returnStates []*domain.State
	ret          domain.Value
	hasRet       bool
	goChecks     []fixpointGoCheck
	// deferredInstr is the defer statement being applied at a
	// return, for its verdict and its allocation sites.
	deferredInstr ssa.Instruction
}

// fixpointGoCheck is a terminator or direct log call started with go,
// judged at the go point and at the returns.
//
//declscope:shared // the engine the other stages run on
type fixpointGoCheck struct {
	instr  ssa.Instruction
	direct bool
	plan   transferCallPlan
	st     *domain.State
}

// analyzeFunction runs the worklist over fn with its entry state,
// updates its functionSummary and findings, and reports whether the summary
// changed.
func (e *fixpointEngine) analyzeFunction(fn *ssa.Function) bool {
	entry := e.entries[fn]
	if entry == nil || entry.Bottom || len(fn.Blocks) == 0 {
		return false
	}
	ctx := &fixpointContext{
		e: e, fn: fn, info: e.infoOf(fn),
		findings:         make(map[ssa.Instruction]checkFinding),
		appliedSummaries: make(map[*ssa.Function]bool),
	}
	defer func() {
		versions := make(map[*ssa.Function]int, len(ctx.appliedSummaries))
		for callee := range ctx.appliedSummaries {
			versions[callee] = e.summaryVersions[callee]
		}
		e.analyzedSummaryVersions[fn] = versions
		e.analyzedEscapedVersion[fn] = e.makerVersions[fn]
	}()
	ins := make([]*domain.State, len(fn.Blocks))
	// phis and phiVals hold, per block, its Phis and, per Phi
	// and predecessor position, the join of the operand
	// values that edge has carried. The edge states
	// themselves are not kept: a Phi reads no more of one
	// than its operand, and keeping a state per edge beside
	// the entry state per block is the live-state bound the
	// corpus memory sits at.
	phis := make([][]*ssa.Phi, len(fn.Blocks))
	phiVals := make([][][]domain.Value, len(fn.Blocks))
	blockWrites := make([]*fixpointWriteSet, len(fn.Blocks))
	for i, b := range fn.Blocks {
		ins[i] = domain.BottomState()
		for _, instr := range b.Instrs {
			phi, isPhi := instr.(*ssa.Phi)
			if !isPhi {
				break
			}
			phis[i] = append(phis[i], phi)
			vals := make([]domain.Value, len(b.Preds))
			for j := range vals {
				vals[j] = domain.BottomValue()
			}
			phiVals[i] = append(phiVals[i], vals)
		}
		blockWrites[i] = newFixpointWriteSet()
	}
	ins[0] = entry.Clone()
	if fn.Recover != nil {
		ins[fn.Recover.Index].JoinInto(&e.Table, entry, false)
	}
	work := []*ssa.BasicBlock{fn.Blocks[0]}
	if fn.Recover != nil {
		work = append(work, fn.Recover)
	}
	queued := make([]bool, len(fn.Blocks))
	for _, b := range work {
		queued[b.Index] = true
	}
	for len(work) > 0 {
		b := work[len(work)-1]
		work = work[:len(work)-1]
		queued[b.Index] = false
		if ins[b.Index].Bottom {
			continue
		}
		ctx.block = b
		ctx.writes = newFixpointWriteSet()
		succStates := ctx.transferBlock(ins[b.Index], phis[b.Index], phiVals[b.Index])
		blockWrites[b.Index] = ctx.writes
		for _, succ := range succStates {
			st := succ.state
			pred := 0
			for i, p := range succ.block.Preds {
				if p == b {
					pred = i
					break
				}
			}
			// The Phi operands this edge carries join into
			// the successor's Phi values, and the edge state
			// into its entry state. The successor is
			// requeued when either changed: a Phi operand
			// that has only now arrived changes the Phi
			// however the entry state read.
			changed := false
			for i, phi := range phis[succ.block.Index] {
				if pred >= len(phi.Edges) {
					continue
				}
				joined := phiVals[succ.block.Index][i][pred]
				if joined.JoinInto(ctx.transferValue(st, phi.Edges[pred])) {
					phiVals[succ.block.Index][i][pred] = joined
					changed = true
				}
			}
			if ins[succ.block.Index].JoinInto(&e.Table, st, true) {
				changed = true
			}
			if changed && !queued[succ.block.Index] {
				work = append(work, succ.block)
				queued[succ.block.Index] = true
			}
		}
	}
	// Findings of a go terminator, judged at the returns too.
	for _, check := range ctx.goChecks {
		report := ctx.transferVerdictRecv(check.plan, check.st, true)
		for _, ret := range ctx.returnStates {
			if ctx.transferVerdictRecv(check.plan, ret, true) {
				report = true
			}
		}
		ctx.checkRecord(check.instr, check.direct, report)
	}
	e.findings[fn] = ctx.findings

	e.contributeGlobals(ctx.returnStates)
	// The summary reads of the block states only which blocks
	// a run reaches, so the block states and Phi operands are
	// dead before it builds the exit state: the two are not
	// live together.
	reachable := make([]bool, len(ins))
	for i, in := range ins {
		reachable[i] = !in.Bottom
	}
	sum := ctx.summarize(reachable, blockWrites)
	old := e.summaries[fn]
	if old != nil && summaryEqual(e, old, sum) && summaryExitMustEqual(old.exit, sum.exit) {
		// The accumulated summary is the old one: the new
		// round's writes, return and exit are already in it,
		// and its must-write facts are the old ones, so
		// building the accumulation would clone the exit
		// state to join it with a subset of itself.
		return false
	}
	if old != nil {
		sum = summaryAccumulate(e, old, sum)
	}
	e.summaries[fn] = sum
	return !summaryEqual(e, old, sum)
}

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
		exit.JoinInto(&ctx.e.Table, ret, true)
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
