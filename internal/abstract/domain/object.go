// Abstract objects, cells and weak-write keys.
package domain

import (
	"fmt"
	"go/types"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// ObjectTable is the abstract objects of one package's analysis and
// the caches keyed by them and by type: the part of the engine
// the domain operations run on. Capped reports that the object
// cap cut the analysis, as the round cap does.
type ObjectTable struct {
	Objects   []Object
	ObjByKey  map[string]int
	CellTypes map[Cell]types.Type
	Capped    bool
	// GlobalObjs is every global object.
	GlobalObjs []int

	//declscope:shared // the unknown-value caches
	relevantTypes map[types.Type]bool
	//declscope:shared // the unknown-value caches
	unknownValues map[types.Type]Value
	//declscope:shared // the unknown-value caches
	unknownTypeStrings map[types.Type]string
	//declscope:shared // the unknown-value caches
	initialCells map[Cell]Value
}

// NewObjectTable is an empty object table.
func NewObjectTable() ObjectTable {
	return ObjectTable{
		ObjByKey:           make(map[string]int),
		CellTypes:          make(map[Cell]types.Type),
		relevantTypes:      make(map[types.Type]bool),
		unknownValues:      make(map[types.Type]Value),
		unknownTypeStrings: make(map[types.Type]string),
		initialCells:       make(map[Cell]Value),
	}
}

// NewObj returns the Object for key, making it from obj if new.
func (e *ObjectTable) NewObj(key string, obj Object) int {
	if id, ok := e.ObjByKey[key]; ok {
		return id
	}
	obj.TypeKey = e.unknownTypeString(obj.Typ)
	id := len(e.Objects)
	e.Objects = append(e.Objects, obj)
	e.ObjByKey[key] = id
	return id
}

// SiteObj is the Object an instruction makes.
func (e *ObjectTable) SiteObj(instr ssa.Instruction, kind ObjectKind, typ types.Type, loop bool) int {
	return e.NewObj(SiteKey(instr), Object{
		Kind: kind, Typ: typ, SiteFn: instr.Parent(), Loop: loop, DefaultProv: ProvNone,
	})
}

// OriginObj is the unknown object of one origin and type: a
// parameter, one unseen call, one load of an unknown cell. An
// empty origin is the generic unknown object of the type,
// summarizing many instances. single says the origin is one
// concrete instance for the whole run.
func (e *ObjectTable) OriginObj(origin string, typ types.Type, single bool, fn *ssa.Function, depth int) int {
	if origin == "" {
		return e.NewObj("unknown:"+e.unknownTypeString(typ), Object{
			Kind: ObjectUnknown, Typ: typ, Loop: true, Unknown: true, generic: true,
			DefaultProv: ProvUnknown,
		})
	}
	if _, ok := e.ObjByKey["origin:"+origin+":"+e.unknownTypeString(typ)]; !ok && len(e.Objects) >= 100000 {
		// Past the object cap a new origin is the generic
		// unknown object of its type, and the run is capped:
		// every terminator is reported rather than judged on
		// a state the cap cut. The cap is a guard, like the
		// round cap; origins are bounded by sites, parameters,
		// calls and bounded-depth materialized cells.
		e.Capped = true
		return e.OriginObj("", typ, false, nil, 0)
	}
	return e.NewObj("origin:"+origin+":"+e.unknownTypeString(typ), Object{
		Kind: ObjectUnknown, Typ: typ, SiteFn: fn, Unknown: true, Single: single,
		depth: depth, DefaultProv: ProvUnknown,
	})
}

// GlobalObj is the Object a global variable sits in.
func (e *ObjectTable) GlobalObj(g *ssa.Global) int {
	key := fmt.Sprintf("global:%p", g)
	if id, ok := e.ObjByKey[key]; ok {
		return id
	}
	id := e.NewObj(key, Object{
		Kind: ObjectCell, Typ: g.Type(), Loop: true, Global: true,
		DefaultProv: ProvUnknown,
	})
	e.GlobalObjs = append(e.GlobalObjs, id)
	return id
}

// AddrObj is the address of the cell at path in base.
func (e *ObjectTable) AddrObj(base int, path string, typ types.Type) int {
	baseObj := e.Objects[base]
	return e.NewObj(fmt.Sprintf("addr:%d:%s", base, path), Object{
		Kind: ObjectAddr, Typ: typ, SiteFn: baseObj.SiteFn, Loop: baseObj.Loop,
		Unknown: baseObj.Unknown, Global: baseObj.Global, Single: baseObj.Single,
		AddrBase: base, AddrPath: path, DefaultProv: ProvNone,
	})
}

// ObjectKind is what an abstract object stands for.
type ObjectKind int

const (
	ObjectCell ObjectKind = iota // an allocation, a slice, map or channel, a composite
	ObjectEvent
	ObjectLogger
	ObjectContext
	ObjectFunc
	ObjectAddr // the address of a field or element cell of another Object
	ObjectUnknown
)

// Object is an abstract object: the concrete objects one allocation
// site makes, the unknown object of one origin, a global, or the
// address of a cell. Two different objects of one type may alias
// when at least one of them is unknown, a global counting as
// unknown; two sites never do. A write to one weak-writes the
// cells and provenance of the others it may alias, kept by writer
// in the state (WeakKey), and a load or a provenance read
// joins them.
type Object struct {
	Kind ObjectKind
	Typ  types.Type
	// typeKey names typ with package paths, for may-alias and the
	// weak writes kept by type.
	TypeKey string
	Fn      *ssa.Function // for ObjectFunc
	// siteFn is the function its site or origin is in, or nil for a
	// global and the generic unknown object of a type. A site of
	// another function summarizes the instances other calls made.
	SiteFn  *ssa.Function
	Loop    bool // its site is in a loop, or it summarizes many cells
	Unknown bool // the unknown object of one origin
	Global  bool
	// single reports whether an unknown object is one concrete
	// instance for the whole run, as a parameter is: a store
	// through it overwrites that instance's cell, and the weak
	// writes cover its aliases. An origin that summarizes many
	// instances is not single, and a strong update on it needs
	// the site conditions.
	Single bool
	// depth is how many materialized cells an unknown origin is
	// from the parameter, global or call it started at. Past a
	// small depth a materialized origin is the generic unknown
	// object, so p = p.next in a loop does not make a new origin
	// per iteration.
	//declscope:shared // read by unknown-value materialization
	depth int
	//declscope:shared // read by unknown-value materialization
	generic     bool   // the generic unknown object of its type
	AddrBase    int    // for ObjectAddr: the Object whose cell it addresses
	AddrPath    string // for ObjectAddr: the cell path in addrBase
	DefaultProv Prov
}

// MayAliasClass reports whether o is of unknown class for
// may-alias: an unknown object, or a global a parameter may point
// at.
func (o Object) MayAliasClass() bool {
	return o.Unknown || o.Global
}

// Cell is a place that holds an abstract value: a field or element
// of an abstract object, at a path of field and index selections.
// The empty path is what a pointer points to; a path with a "*"
// element is a summary cell (a computed index, a map value, a
// channel element).
type Cell struct {
	Obj  int
	Path string
}

// IsSummary reports whether c is a summary cell, standing for many
// concrete cells.
func (c Cell) IsSummary() bool {
	return strings.Contains(c.Path, "*")
}

// FieldPath extends path by one selection.
func FieldPath(path string, sel string) string {
	if path == "" {
		return sel
	}
	return path + "." + sel
}

// WeakKey names the cells a weak write reaches: the same path
// in every object of one type. The writes are kept by writer
// object, so a load joins every writer but its own object, and a
// known-site writer only when the cell read is an unknown object's:
// that is the may-alias fan-out with the unmaterialized alias cells
// left unmaterialized, and nothing dropped.
type WeakKey struct {
	TypeKey string
	Path    string
}

// objectSummaryPath reports whether path ends in a summary
// element selection.
func objectSummaryPath(path string) bool {
	return path == "*" || strings.HasSuffix(path, ".*")
}

// cellsMayAlias reports whether a write to a may reach b.
//
//declscope:shared // asked by the must-write drops
func (e *ObjectTable) cellsMayAlias(a, b Cell) bool {
	if a == b {
		return true
	}
	if a.Obj == b.Obj && (a.Path == "" || b.Path == "" ||
		strings.HasPrefix(a.Path, b.Path+".") ||
		strings.HasPrefix(b.Path, a.Path+".")) {
		// A composite cell and a cell of its field are the
		// same storage read at two shapes: a store to the
		// field makes a fact about the composite stale, and
		// a store of the composite makes a fact about the
		// field stale.
		return true
	}
	if a.Obj == b.Obj && (objectSummaryPath(a.Path) || objectSummaryPath(b.Path)) {
		// A summary element cell and a constant-index cell
		// of the same object may be the same element.
		return true
	}
	if a.Path != b.Path {
		return false
	}
	ao, bo := e.Objects[a.Obj], e.Objects[b.Obj]
	return ao.TypeKey == bo.TypeKey &&
		(ao.MayAliasClass() || bo.MayAliasClass())
}

// objectsMayAlias reports whether a provenance write to b
// may reach a: the same object, or objects of one type at least
// one of which is of unknown class.
//
//declscope:shared // asked by the must-write drops
func (e *ObjectTable) objectsMayAlias(a, b int) bool {
	if a == b {
		return true
	}
	ao, bo := e.Objects[a], e.Objects[b]
	return ao.TypeKey == bo.TypeKey &&
		(ao.MayAliasClass() || bo.MayAliasClass())
}
