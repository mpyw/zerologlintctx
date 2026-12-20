package abstract

import (
	"fmt"
	"go/types"
	"sort"
	"strconv"

	"golang.org/x/tools/go/analysis/passes/buildssa"
	"golang.org/x/tools/go/ssa"
)

// fixpointEngine is one package's analysis: the abstract objects, the entry
// state and summary of each function, and the findings of the last
// analysis of each function.
//
//declscope:shared // the engine the other stages run on
type fixpointEngine struct {
	objects   []domainObject
	cellTypes map[domainCell]types.Type

	entries          map[*ssa.Function]*domainState
	summaries        map[*ssa.Function]*functionSummary
	findings         map[*ssa.Function]map[ssa.Instruction]checkFinding
	callEdges        map[*ssa.Function]map[*ssa.Function]bool
	closureCreations map[int]*domainState // join of creation states, for a literal never called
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
	// relevantTypes caches domainRelevantType.
	relevantTypes map[types.Type]bool
	// cellsByObj is every cell ever materialized, by object, so
	// a summary load or a havoc reads one object's cells rather
	// than scanning the state.
	cellsByObj map[int][]domainCell
	//
	//declscope:private
	cellSeen map[domainCell]bool
	// globalObjs is every global object, and globals the
	// flow-insensitive join of their cells and of the provenance
	// of what they hold, joined into every entry state.
	globalObjs []int
	globals    *domainState
	// writtenCells is every cell a function has written, kept
	// through cell pruning so its summary exit still holds them.
	writtenCells map[*ssa.Function]map[domainCell]bool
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
	maxRoundsCap  int
	entryWeakIDs  map[*ssa.Function]map[int64]bool
	unknownValues map[types.Type]domainValue
	// typeStrings caches domainTypeString by type, and
	// initialCells the initial value of a cell: both are asked
	// at every path join and every havoc, and a type string is
	// built by walking the type.
	typeStrings  map[types.Type]string
	initialCells map[domainCell]domainValue
	// capped is whether the round cap fired; check.go then
	// reports every terminator.
	capped bool

	//declscope:private
	objByKey map[string]int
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

// fixpointStats is the size of the analysis, for the debug log:
// functions analyzed, objects made, summary rounds, and whether
// a cap fired.
//
//declscope:shared // the engine the other stages run on
func (e *fixpointEngine) fixpointStats() (funcs, objects, rounds int, capped bool) {
	return len(e.funcList), len(e.objects), e.rounds, e.capped
}

//declscope:shared // the engine the other stages run on
func newFixpointEngine() *fixpointEngine {
	return &fixpointEngine{
		objByKey:                make(map[string]int),
		cellTypes:               make(map[domainCell]types.Type),
		funcs:                   make(map[*ssa.Function]bool),
		entries:                 make(map[*ssa.Function]*domainState),
		summaries:               make(map[*ssa.Function]*functionSummary),
		findings:                make(map[*ssa.Function]map[ssa.Instruction]checkFinding),
		infos:                   make(map[*ssa.Function]*fixpointFuncInfo),
		callEdges:               make(map[*ssa.Function]map[*ssa.Function]bool),
		closureCreations:        make(map[int]*domainState),
		escaped:                 make(map[int]bool),
		deferredSeen:            make(map[ssa.Instruction]*summaryDeferredSeen),
		deferredJudged:          make(map[ssa.Instruction]bool),
		extraFindings:           make(map[*ssa.Function]map[ssa.Instruction]checkFinding),
		analyzedEntryVersions:   make(map[*ssa.Function]int),
		entryVersions:           make(map[*ssa.Function]int),
		makerVersions:           make(map[*ssa.Function]int),
		relevantTypes:           make(map[types.Type]bool),
		cellsByObj:              make(map[int][]domainCell),
		cellSeen:                make(map[domainCell]bool),
		globals:                 domainNewState(),
		summaryVersions:         make(map[*ssa.Function]int),
		analyzedSummaryVersions: make(map[*ssa.Function]map[*ssa.Function]int),
		analyzedEscapedVersion:  make(map[*ssa.Function]int),
		entryWeakIDs:            make(map[*ssa.Function]map[int64]bool),
		unknownValues:           make(map[types.Type]domainValue),
		typeStrings:             make(map[types.Type]string),
		initialCells:            make(map[domainCell]domainValue),
		writtenCells:            make(map[*ssa.Function]map[domainCell]bool),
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
	e.objects = nil
	e.cellTypes = nil
	e.entries = nil
	e.summaries = nil
	e.closureCreations = nil
	e.deferredSeen = nil
	e.globals = nil
	e.writtenCells = nil
	e.cellsByObj = nil
	e.cellSeen = nil
	e.identityCache = nil
	e.bindingIdentities = nil
	e.bindingAmbiguous = nil
	e.identityAncestors = nil
	e.infos = nil
	e.unknownValues = nil
	e.typeStrings = nil
	e.initialCells = nil
	e.relevantTypes = nil
	e.objByKey = nil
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
			e.summarySeedUnknown(init, domainNewState())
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
			e.summarySeedUnknown(fn, domainNewState())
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
					if entry == nil || entry.bottom || len(fn.Blocks) == 0 {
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
		if entry, ok := e.entries[fn]; ok && entry != nil && !entry.bottom {
			continue
		}
		made := false
		for obj := range e.closureCreations {
			if e.objects[obj].fn == fn {
				made = true
				break
			}
		}
		if made {
			continue
		}
		e.recordCallEdge(fn.Parent(), fn)
		if e.summarySeedUnknown(fn, domainNewState()) {
			seeded = true
		}
	}
	for obj, creation := range e.closureCreations {
		fn := e.objects[obj].fn
		if fn == nil || e.escaped[obj] {
			continue
		}
		if entry, ok := e.entries[fn]; ok && entry != nil && !entry.bottom &&
			fn.Synthetic == "" {
			// A literal with an entry from its calls is
			// judged there. A synthetic wrapper's calls are
			// taken by the wrapper plan, so its entry is
			// only these creations, joined over every
			// binding it was made with.
			continue
		}
		// The bindings are the captured values at creation.
		st := creation.clone()
		for i, free := range fn.FreeVars {
			cell := domainCell{obj: obj, path: "bind" + strconv.Itoa(i)}
			if val, ok := st.cells[cell]; ok {
				st.vals[free] = val.clone()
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
		st := seen.state.clone()
		ctx.deferredInstr = instr
		ctx.transferApplyDeferredAction(st, seen.action.clone())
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

// newObj returns the domainObject for key, making it from obj if new.
func (e *fixpointEngine) newObj(key string, obj domainObject) int {
	if id, ok := e.objByKey[key]; ok {
		return id
	}
	obj.typeKey = e.domainTypeString(obj.typ)
	id := len(e.objects)
	e.objects = append(e.objects, obj)
	e.objByKey[key] = id
	return id
}

// siteObj is the domainObject an instruction makes.
//
//declscope:shared // the engine the other stages run on
func (e *fixpointEngine) siteObj(instr ssa.Instruction, kind domainObjectKind, typ types.Type, loop bool) int {
	return e.newObj(domainSiteKey(instr), domainObject{
		kind: kind, typ: typ, siteFn: instr.Parent(), loop: loop, defaultProv: domainProvNone,
	})
}

// originObj is the unknown object of one origin and type: a
// parameter, one unseen call, one load of an unknown cell. An
// empty origin is the generic unknown object of the type,
// summarizing many instances. single says the origin is one
// concrete instance for the whole run.
//
//declscope:shared // the engine the other stages run on
func (e *fixpointEngine) originObj(origin string, typ types.Type, single bool, fn *ssa.Function, depth int) int {
	if origin == "" {
		return e.newObj("unknown:"+e.domainTypeString(typ), domainObject{
			kind: domainObjectUnknown, typ: typ, loop: true, unknown: true, generic: true,
			defaultProv: domainProvUnknown,
		})
	}
	if _, ok := e.objByKey["origin:"+origin+":"+e.domainTypeString(typ)]; !ok && len(e.objects) >= 100000 {
		// Past the object cap a new origin is the generic
		// unknown object of its type, and the run is capped:
		// every terminator is reported rather than judged on
		// a state the cap cut. The cap is a guard, like the
		// round cap; origins are bounded by sites, parameters,
		// calls and bounded-depth materialized cells.
		e.capped = true
		return e.originObj("", typ, false, nil, 0)
	}
	return e.newObj("origin:"+origin+":"+e.domainTypeString(typ), domainObject{
		kind: domainObjectUnknown, typ: typ, siteFn: fn, unknown: true, single: single,
		depth: depth, defaultProv: domainProvUnknown,
	})
}

// registerCell records cell in the per-object registry, once.
//
//declscope:shared // the engine the other stages run on
func (e *fixpointEngine) registerCell(cell domainCell) {
	if e.cellSeen[cell] {
		return
	}
	e.cellSeen[cell] = true
	e.cellsByObj[cell.obj] = append(e.cellsByObj[cell.obj], cell)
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
	if maker := e.objects[obj].siteFn; maker != nil {
		e.makerVersions[maker]++
	}
}

// joinGlobalsIntoEntries joins the global state into every entry
// state, and reports whether any entry grew. A global cell joins
// its initial unknown value too: what another package stored
// there is part of what a load reads.
func (e *fixpointEngine) joinGlobalsIntoEntries() bool {
	if len(e.globals.cells) == 0 && len(e.globals.prov) == 0 {
		return false
	}
	changed := false
	for fn, entry := range e.entries {
		if entry == nil || entry.bottom {
			continue
		}
		call := domainNewState()
		for cell, val := range e.globals.cells {
			joined := val.clone()
			joined.joinInto(e.domainInitialCellValue(cell))
			call.cells[cell] = joined
		}
		for obj, prov := range e.globals.prov {
			call.prov[obj] = prov
		}
		for obj := range e.globals.concurrent {
			call.concurrent[obj] = true
		}
		if entry.joinIntoMust(e, call, false, false) {
			e.entryVersions[fn]++
			changed = true
		}
	}
	return changed
}

// contributeGlobals joins what a function's returns hold in
// global cells, and the provenance of what those cells hold,
// into the global state.
func (e *fixpointEngine) contributeGlobals(returnStates []*domainState) {
	for _, ret := range returnStates {
		for cell, val := range ret.cells {
			if !e.objects[cell.obj].global {
				continue
			}
			if cur, ok := e.globals.cells[cell]; ok {
				joined := cur.clone()
				if joined.joinInto(val) {
					e.globals.cells[cell] = joined
				}
			} else {
				e.globals.cells[cell] = val.clone()
			}
			var addProv func(v domainValue)
			addProv = func(v domainValue) {
				for _, t := range v.points.tokens {
					if t >= 0 {
						if prov, ok := ret.prov[int(t)]; ok {
							e.globals.prov[int(t)] |= prov
						}
					}
				}
				for _, f := range v.fields {
					addProv(*f)
				}
			}
			addProv(val)
		}
		for obj := range ret.concurrent {
			if e.objects[obj].global {
				e.globals.concurrent[obj] = true
			}
		}
	}
}

// globalObj is the domainObject a global variable sits in.
//
//declscope:shared // the engine the other stages run on
func (e *fixpointEngine) globalObj(g *ssa.Global) int {
	key := fmt.Sprintf("global:%p", g)
	if id, ok := e.objByKey[key]; ok {
		return id
	}
	id := e.newObj(key, domainObject{
		kind: domainObjectCell, typ: g.Type(), loop: true, global: true,
		defaultProv: domainProvUnknown,
	})
	e.globalObjs = append(e.globalObjs, id)
	return id
}

// addrObj is the address of the cell at path in base.
//
//declscope:shared // the engine the other stages run on
func (e *fixpointEngine) addrObj(base int, path string, typ types.Type) int {
	baseObj := e.objects[base]
	return e.newObj(fmt.Sprintf("addr:%d:%s", base, path), domainObject{
		kind: domainObjectAddr, typ: typ, siteFn: baseObj.siteFn, loop: baseObj.loop,
		unknown: baseObj.unknown, global: baseObj.global, single: baseObj.single,
		addrBase: base, addrPath: path, defaultProv: domainProvNone,
	})
}

// funcObj is the token of a declared function used as a value.
//
//declscope:shared // the engine the other stages run on
func (e *fixpointEngine) funcObj(fn *ssa.Function) int {
	e.ensureFunc(fn)
	return e.newObj(fmt.Sprintf("func:%p", fn), domainObject{
		kind: domainObjectFunc, typ: fn.Type(), fn: fn, siteFn: fn.Parent(),
		defaultProv: domainProvNone,
	})
}

// closureObj is the token a MakeClosure instruction makes.
//
//declscope:shared // the engine the other stages run on
func (e *fixpointEngine) closureObj(instr ssa.Instruction, fn *ssa.Function, loop bool) int {
	e.ensureFunc(fn)
	return e.newObj(domainSiteKey(instr), domainObject{
		kind: domainObjectFunc, typ: fn.Type(), fn: fn, siteFn: instr.Parent(), loop: loop,
		defaultProv: domainProvNone,
	})
}

// fixpointFuncInfo is what is known of a function's control flow: which
// blocks are in a loop, and which values are live where. The live
// sets are bitsets over the function's values: a map per block and
// per instruction, kept for every function of a package, is more
// memory than the states it prunes.
type fixpointFuncInfo struct {
	//declscope:shared // the engine the other stages run on
	loopBlock []bool
	// valueIndex numbers the values of the function, for the
	// live bitsets.
	valueIndex map[ssa.Value]int
	//declscope:shared // the engine the other stages run on
	liveIn [][]uint64
	//declscope:shared // the engine the other stages run on
	liveBefore map[ssa.Instruction][]uint64
}

// fixpointLiveHas reports whether v is in the live bitset bits.
//
//declscope:shared // the engine the other stages run on
func (info *fixpointFuncInfo) fixpointLiveHas(bits []uint64, v ssa.Value) bool {
	i, ok := info.valueIndex[v]
	return ok && bits[i/64]&(1<<uint(i%64)) != 0
}

func (e *fixpointEngine) infoOf(fn *ssa.Function) *fixpointFuncInfo {
	if info, ok := e.infos[fn]; ok {
		return info
	}
	info := &fixpointFuncInfo{
		loopBlock:  fixpointLoopBlocks(fn),
		valueIndex: make(map[ssa.Value]int),
		liveBefore: make(map[ssa.Instruction][]uint64),
	}
	index := func(v ssa.Value) {
		if v != nil {
			if _, ok := info.valueIndex[v]; !ok {
				info.valueIndex[v] = len(info.valueIndex)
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
	words := (len(info.valueIndex) + 63) / 64
	set := func(bits []uint64, v ssa.Value) {
		if i, ok := info.valueIndex[v]; ok {
			bits[i/64] |= 1 << uint(i%64)
		}
	}
	clear := func(bits []uint64, v ssa.Value) {
		if i, ok := info.valueIndex[v]; ok {
			bits[i/64] &^= 1 << uint(i%64)
		}
	}
	info.liveIn = make([][]uint64, len(fn.Blocks))
	for i := range info.liveIn {
		info.liveIn[i] = make([]uint64, words)
	}
	// liveOut is the set live at the end of b: the live-in of its
	// successors, with a Phi operand used at the end of the
	// predecessor it comes from.
	liveOut := func(b *ssa.BasicBlock) []uint64 {
		live := make([]uint64, words)
		for _, succ := range b.Succs {
			for i, w := range info.liveIn[succ.Index] {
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
				if live[w] != info.liveIn[i][w] {
					changed = true
				}
			}
			info.liveIn[i] = live
		}
	}
	// Live-before sets, for pruning the state at each instruction.
	for _, b := range fn.Blocks {
		live := liveOut(b)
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
			info.liveBefore[instr] = before
			live = before
		}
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

// fixpointWriteSet is the cells and provenances a block writes.
type fixpointWriteSet struct {
	//declscope:shared // transfer.go records the writes of a block in it
	cells map[domainCell]bool
	//declscope:shared // transfer.go records the writes of a block in it
	prov map[int]bool
	// weakCells and weakProv are the weak writes of the block,
	// by key and writer: a summary's exit weak layer holds only
	// the weak writes its function made.
	weakCells map[domainWeakKey]map[int]bool
	weakProv  map[string]map[int]bool
}

func newFixpointWriteSet() *fixpointWriteSet {
	return &fixpointWriteSet{
		cells: make(map[domainCell]bool), prov: make(map[int]bool),
		weakCells: make(map[domainWeakKey]map[int]bool),
		weakProv:  make(map[string]map[int]bool),
	}
}

// recordWeakCell records a weak cell write of the block.
//
//declscope:shared // the engine the other stages run on
func (w *fixpointWriteSet) recordWeakCell(key domainWeakKey, writer int) {
	if w.weakCells[key] == nil {
		w.weakCells[key] = make(map[int]bool)
	}
	w.weakCells[key][writer] = true
}

// recordWeakProv records a weak provenance write of the block.
//
//declscope:shared // the engine the other stages run on
func (w *fixpointWriteSet) recordWeakProv(typeKey string, writer int) {
	if w.weakProv[typeKey] == nil {
		w.weakProv[typeKey] = make(map[int]bool)
	}
	w.weakProv[typeKey][writer] = true
}

func (w *fixpointWriteSet) union(o *fixpointWriteSet) {
	for c := range o.cells {
		w.cells[c] = true
	}
	for obj := range o.prov {
		w.prov[obj] = true
	}
	for key, writers := range o.weakCells {
		for writer := range writers {
			w.recordWeakCell(key, writer)
		}
	}
	for typeKey, writers := range o.weakProv {
		for writer := range writers {
			w.recordWeakProv(typeKey, writer)
		}
	}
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

	returnStates []*domainState
	ret          domainValue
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
	st     *domainState
}

// analyzeFunction runs the worklist over fn with its entry state,
// updates its functionSummary and findings, and reports whether the summary
// changed.
func (e *fixpointEngine) analyzeFunction(fn *ssa.Function) bool {
	entry := e.entries[fn]
	if entry == nil || entry.bottom || len(fn.Blocks) == 0 {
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
	ins := make([]*domainState, len(fn.Blocks))
	edges := make(map[[2]int]*domainState)
	blockWrites := make([]*fixpointWriteSet, len(fn.Blocks))
	for i := range ins {
		ins[i] = domainBottomState()
		blockWrites[i] = newFixpointWriteSet()
	}
	ins[0] = entry.clone()
	if fn.Recover != nil {
		ins[fn.Recover.Index].joinInto(e, entry, false)
	}
	work := []*ssa.BasicBlock{fn.Blocks[0]}
	if fn.Recover != nil {
		work = append(work, fn.Recover)
	}
	queued := make(map[*ssa.BasicBlock]bool)
	for _, b := range work {
		queued[b] = true
	}
	for len(work) > 0 {
		b := work[len(work)-1]
		work = work[:len(work)-1]
		queued[b] = false
		if ins[b.Index].bottom {
			continue
		}
		ctx.block = b
		ctx.writes = newFixpointWriteSet()
		_, succStates := ctx.transferBlock(ins[b.Index], edges)
		blockWrites[b.Index] = ctx.writes
		succList := make([]*ssa.BasicBlock, 0, len(succStates))
		for succ := range succStates {
			succList = append(succList, succ)
		}
		sort.Slice(succList, func(i, j int) bool { return succList[i].Index < succList[j].Index })
		for _, succ := range succList {
			st := succStates[succ]
			key := [2]int{b.Index, succ.Index}
			edge := edges[key]
			if edge == nil {
				edge = domainBottomState()
				edges[key] = edge
			}
			if edge.joinInto(e, st, true) {
				// The successor is requeued even when its entry
				// state did not grow: a Phi there takes its
				// value from the edge states, and an edge that
				// has only now arrived changes the Phi.
				ins[succ.Index].joinInto(e, st, true)
				if !queued[succ] {
					work = append(work, succ)
					queued[succ] = true
				}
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
	sum := ctx.summarize(ins, blockWrites)
	old := e.summaries[fn]
	if old != nil {
		sum = summaryAccumulate(e, old, sum)
	}
	e.summaries[fn] = sum
	return !summaryEqual(e, old, sum)
}

// summarize builds the summary of fn from the states and writes of
// its last analysis.
func (ctx *fixpointContext) summarize(ins []*domainState, blockWrites []*fixpointWriteSet) *functionSummary {
	sum := &functionSummary{
		ret: ctx.ret, hasRet: ctx.hasRet,
		mayCells: make(map[domainCell]bool), mustCells: make(map[domainCell]bool),
		mayProv: make(map[int]bool), mustProv: make(map[int]bool),
	}
	for _, w := range blockWrites {
		for c := range w.cells {
			sum.mayCells[c] = true
			if ctx.e.writtenCells[ctx.fn] == nil {
				ctx.e.writtenCells[ctx.fn] = make(map[domainCell]bool)
			}
			ctx.e.writtenCells[ctx.fn][c] = true
		}
		for obj := range w.prov {
			sum.mayProv[obj] = true
		}
	}
	// Must-writes: intersection over the paths from the entry to a
	// return. A block that no run reaches constrains nothing.
	mustIn := make([]*fixpointWriteSet, len(ctx.fn.Blocks))
	for i := range mustIn {
		mustIn[i] = nil // nil is "every write", the top of the lattice
	}
	mustIn[0] = newFixpointWriteSet()
	if ctx.fn.Recover != nil {
		mustIn[ctx.fn.Recover.Index] = newFixpointWriteSet()
	}
	for changed := true; changed; {
		changed = false
		for _, b := range ctx.fn.Blocks {
			if ins[b.Index].bottom || mustIn[b.Index] == nil {
				continue
			}
			out := newFixpointWriteSet()
			out.union(mustIn[b.Index])
			out.union(blockWrites[b.Index])
			for _, succ := range b.Succs {
				if ins[succ.Index].bottom {
					continue
				}
				if mustIn[succ.Index] == nil {
					mustIn[succ.Index] = out
					changed = true
					continue
				}
				for c := range mustIn[succ.Index].cells {
					if !out.cells[c] {
						delete(mustIn[succ.Index].cells, c)
						changed = true
					}
				}
				for obj := range mustIn[succ.Index].prov {
					if !out.prov[obj] {
						delete(mustIn[succ.Index].prov, obj)
						changed = true
					}
				}
			}
		}
	}
	first := true
	for _, b := range ctx.fn.Blocks {
		if ins[b.Index].bottom || mustIn[b.Index] == nil {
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
		out := newFixpointWriteSet()
		out.union(mustIn[b.Index])
		out.union(blockWrites[b.Index])
		if first {
			for c := range out.cells {
				sum.mustCells[c] = true
			}
			for obj := range out.prov {
				sum.mustProv[obj] = true
			}
			first = false
			continue
		}
		for c := range sum.mustCells {
			if !out.cells[c] {
				delete(sum.mustCells, c)
			}
		}
		for obj := range sum.mustProv {
			if !out.prov[obj] {
				delete(sum.mustProv, obj)
			}
		}
	}
	// The exit state, kept to what the function may write.
	exit := domainBottomState()
	for _, ret := range ctx.returnStates {
		exit.joinInto(ctx.e, ret, true)
	}
	if !exit.bottom {
		filtered := domainNewState()
		for cell := range sum.mayCells {
			if val, ok := exit.cells[cell]; ok {
				filtered.cells[cell] = val
			}
		}
		for obj := range sum.mayProv {
			if p, ok := exit.prov[obj]; ok {
				filtered.prov[obj] = p
			}
		}
		for obj := range exit.concurrent {
			filtered.concurrent[obj] = true
		}
		// A must-write fact crosses back to a caller only where
		// this function wrote what it guards on every path to a
		// return: a fact carried into the entry is true at the
		// call that carried it, not after every call, and
		// installing it at another call would silence a read of
		// what that caller stored before the call.
		for key, fact := range exit.mustCells {
			written := len(fact.cells) > 0
			for _, cell := range fact.cells {
				if !sum.mustCells[cell] {
					written = false
				}
			}
			if written {
				filtered.mustCells[key] = fact
			}
		}
		for key, prov := range exit.mustProv {
			written := false
			for _, t := range domainMustTokens(key) {
				if t >= 0 && sum.mustProv[int(t)] {
					written = true
				}
			}
			if written {
				filtered.mustProv[key] = prov
			}
		}
		for key, alias := range exit.mustAlias {
			filtered.mustAlias[key] = alias
		}
		// The exit weak layer holds only the weak writes this
		// function made, not the layer it inherited from its
		// entry: applying a summary joins its writes, and the
		// inherited layer is already in the caller, or reaches
		// it through the entry joins.
		weak := newFixpointWriteSet()
		for _, w := range blockWrites {
			weak.union(w)
		}
		for key, writers := range weak.weakCells {
			for writer := range writers {
				if val, ok := exit.weakCells[key][writer]; ok {
					filtered.domainWeakCellWrite(key, writer, val)
				}
			}
		}
		for typeKey, writers := range weak.weakProv {
			for writer := range writers {
				if prov, ok := exit.weakProv[typeKey][writer]; ok {
					filtered.domainWeakProvWrite(typeKey, writer, prov)
				}
			}
		}
		exit = filtered
	}
	sum.exit = exit
	return sum
}
