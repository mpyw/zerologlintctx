// Types of the domain: relevance, composites, unknown and zero values.
package domain

import (
	"fmt"
	"go/types"
	"strconv"

	"golang.org/x/tools/go/ssa"

	"github.com/mpyw/zerologlintctx/internal/zerologapi"
)

// RelevantType reports whether a value of type t may carry
// what the verdict reads: a zerolog value, a context, a func value
// whose summary writes, an interface that may hold any of those,
// or a composite or container that may hold a relevant value.
// The state holds no token, cell, weak write or provenance for an
// irrelevant type (the relevance slicing of docs/REDESIGN.md,
// step 5); a basic value is kept only as a constant.
func (e *ObjectTable) RelevantType(t types.Type) bool {
	if t == nil {
		return false
	}
	if v, ok := e.relevantTypes[t]; ok {
		return v
	}
	v, tainted := e.unknownRelevantTypeIn(t, make(map[types.Type]bool))
	if !tainted {
		if e.relevantTypes == nil {
			e.relevantTypes = make(map[types.Type]bool)
		}
		e.relevantTypes[t] = v
	}
	return v
}

// unknownRelevantTypeIn is RelevantType under the types
// already being decided in active: a cycle through a recursive
// type contributes nothing by itself, and a result that depended
// on that is tainted and not cached, since the ancestor may yet
// turn out relevant through another field.
func (e *ObjectTable) unknownRelevantTypeIn(t types.Type, active map[types.Type]bool) (bool, bool) {
	if zerologapi.TypeOf(t) != zerologapi.TypeNone || zerologapi.IsContextType(t) {
		return true, false
	}
	if v, ok := e.relevantTypes[t]; ok {
		return v, false
	}
	if active[t] {
		return false, true
	}
	active[t] = true
	defer delete(active, t)
	anyOf := func(ts []types.Type) (bool, bool) {
		tainted := false
		for _, ft := range ts {
			v, tt := e.unknownRelevantTypeIn(ft, active)
			tainted = tainted || tt
			if v {
				return true, tainted
			}
		}
		return false, tainted
	}
	switch u := t.Underlying().(type) {
	case *types.Basic:
		return u.Kind() == types.UnsafePointer, false
	case *types.Pointer:
		return e.unknownRelevantTypeIn(u.Elem(), active)
	case *types.Slice:
		return e.unknownRelevantTypeIn(u.Elem(), active)
	case *types.Map:
		return e.unknownRelevantTypeIn(u.Elem(), active)
	case *types.Chan:
		return e.unknownRelevantTypeIn(u.Elem(), active)
	case *types.Array:
		return e.unknownRelevantTypeIn(u.Elem(), active)
	case *types.Interface, *types.Signature:
		// An interface may hold a zerolog value or a func
		// literal; a func value's summary may write what it
		// captured, whatever its signature says.
		return true, false
	case *types.Struct:
		fields := make([]types.Type, u.NumFields())
		for i := range fields {
			fields[i] = u.Field(i).Type()
		}
		return anyOf(fields)
	case *types.Tuple:
		fields := make([]types.Type, u.Len())
		for i := range fields {
			fields[i] = u.At(i).Type()
		}
		return anyOf(fields)
	}
	return false, false
}

// BasicType reports whether t is a basic type whose value
// the state keeps as a constant, for branch and index folding.
func BasicType(t types.Type) bool {
	if t == nil {
		return false
	}
	basic, ok := t.Underlying().(*types.Basic)
	return ok && basic.Kind() != types.UnsafePointer
}

// KeepType reports whether the state holds a value of type
// t at all: a relevant type, or a basic type as a constant.
func (e *ObjectTable) KeepType(t types.Type) bool {
	return BasicType(t) || e.RelevantType(t)
}

// unknownTypeString names a type with package paths, for unknown
// objects, cached by type in the engine.
//
//declscope:shared // object keys are type strings
func (e *ObjectTable) unknownTypeString(t types.Type) string {
	if s, ok := e.unknownTypeStrings[t]; ok {
		return s
	}
	s := types.TypeString(t, func(p *types.Package) string { return p.Path() })
	if e.unknownTypeStrings == nil {
		e.unknownTypeStrings = make(map[types.Type]string)
	}
	e.unknownTypeStrings[t] = s
	return s
}

// IsComposite reports whether a value of type t is held by its
// fields: a struct or array that is not a zerolog type, or a tuple.
func IsComposite(t types.Type) bool {
	if zerologapi.TypeOf(t) != zerologapi.TypeNone {
		return false
	}
	switch u := t.Underlying().(type) {
	case *types.Struct, *types.Tuple:
		return true
	case *types.Array:
		// A huge array is one cell, not a field per element:
		// [1<<20]byte in a corpus module must not make a
		// million cells.
		return u.Len() <= 1024
	}
	return false
}

// FieldTypes returns the types of the fields of a composite type.
func FieldTypes(t types.Type) []types.Type {
	switch u := t.Underlying().(type) {
	case *types.Struct:
		out := make([]types.Type, u.NumFields())
		for i := range out {
			out[i] = u.Field(i).Type()
		}
		return out
	case *types.Array:
		out := make([]types.Type, u.Len())
		for i := range out {
			out[i] = u.Elem()
		}
		return out
	case *types.Tuple:
		out := make([]types.Type, u.Len())
		for i := range out {
			out[i] = u.At(i).Type()
		}
		return out
	}
	return nil
}

// UnknownValue is a value of type t the analysis cannot see,
// with no origin it can name: the generic unknown object of its
// type, summarizing many instances.
func (e *ObjectTable) UnknownValue(t types.Type) Value {
	if t == nil {
		return TokenValue(TokenUnknown)
	}
	if v, ok := e.unknownValues[t]; ok {
		return v
	}
	v := e.UnknownOriginValue(t, "", false, nil)
	if e.unknownValues == nil {
		e.unknownValues = make(map[types.Type]Value)
	}
	e.unknownValues[t] = v
	return v
}

// UnknownOriginValue is a value of type t from the unknown
// origin origin names, in the function fn: one unknown object of
// that origin and type. single says the origin is one concrete
// instance for the whole run, as a parameter is. An empty origin
// is the generic unknown object of the type. The fields of a
// composite value are origins under it, field by field.
func (e *ObjectTable) UnknownOriginValue(t types.Type, origin string, single bool, fn *ssa.Function) Value {
	return e.unknownOriginDepth(t, origin, single, fn, 0)
}

// unknownOriginDepth is UnknownOriginValue for an
// origin depth materialized cells from its root.
func (e *ObjectTable) unknownOriginDepth(t types.Type, origin string, single bool, fn *ssa.Function, depth int) Value {
	if t == nil {
		return TokenValue(TokenUnknown)
	}
	if IsComposite(t) {
		v := Value{Fields: make(map[int]*Value)}
		for i, ft := range FieldTypes(t) {
			if !e.KeepType(ft) {
				continue
			}
			fieldOrigin := ""
			if origin != "" {
				fieldOrigin = origin + "/" + strconv.Itoa(i)
			}
			f := e.unknownOriginDepth(ft, fieldOrigin, single, fn, depth)
			v.Fields[i] = &f
		}
		return v
	}
	if !e.RelevantType(t) {
		return Value{}
	}
	switch t.Underlying().(type) {
	case *types.Pointer, *types.Interface, *types.Slice, *types.Map, *types.Chan:
		v := ObjectValue(e.OriginObj(origin, t, single, fn, depth))
		if zerologapi.IsContextType(t) {
			v.Fresh = OtherOnly
		}
		return v
	case *types.Signature:
		return TokenValue(TokenUnknown)
	}
	if zerologapi.TypeOf(t) != zerologapi.TypeNone {
		return ObjectValue(e.OriginObj(origin, t, single, fn, depth))
	}
	return Value{}
}

// MaterializedValue is the unknown value a load of cell
// first materializes, for an unknown or global object: the origin
// of that cell, one deeper than its object. Past the depth bound,
// and for the generic unknown object, it is the generic unknown
// object of the type, so a recursive type does not make a new
// origin per load in a loop.
func (e *ObjectTable) MaterializedValue(t types.Type, cell Cell) Value {
	obj := e.Objects[cell.Obj]
	if obj.depth >= 2 || obj.generic {
		return e.UnknownValue(t)
	}
	return e.unknownOriginDepth(t,
		fmt.Sprintf("cell:%d:%s", cell.Obj, cell.Path), false, nil, obj.depth+1)
}

// ZeroValue is the zero value of type t. A zerolog value in it holds
// the Object site (the cell it sits in, or its address), whose
// provenance is none; site is -1 when there is none, and the value
// is then unknown.
func (e *ObjectTable) ZeroValue(t types.Type, site int) Value {
	if t == nil {
		return Value{}
	}
	if zerologapi.TypeOf(t) != zerologapi.TypeNone {
		// A *Logger or *Event zero is nil; a Logger or Context zero
		// is a value with no context.
		if _, isPtr := types.Unalias(t).Underlying().(*types.Pointer); isPtr {
			return TokenValue(TokenNil)
		}
		if site < 0 {
			return e.UnknownValue(t)
		}
		return ObjectValue(site)
	}
	if IsComposite(t) {
		v := Value{Fields: make(map[int]*Value)}
		for i, ft := range FieldTypes(t) {
			if !e.KeepType(ft) {
				continue
			}
			fsite := -1
			if site >= 0 {
				fsite = e.AddrObj(site, strconv.Itoa(i), ft)
			}
			f := e.ZeroValue(ft, fsite)
			v.Fields[i] = &f
		}
		return v
	}
	if !e.RelevantType(t) {
		return Value{}
	}
	switch t.Underlying().(type) {
	case *types.Pointer, *types.Interface, *types.Signature,
		*types.Slice, *types.Map, *types.Chan:
		v := TokenValue(TokenNil)
		if zerologapi.IsContextType(t) {
			v.Fresh = OtherOnly
		}
		return v
	}
	return Value{}
}

// SiteKey names an instruction as an allocation site.
func SiteKey(instr ssa.Instruction) string {
	return fmt.Sprintf("site:%p", instr)
}

// ProvOf is the provenance of obj in s: its own, or its
// default, joined with the weak provenance writes of its type by
// every writer but itself, a known-site writer counting only when
// obj is of unknown class. That join is the may-alias fan-out of
// an in-place write, read where the provenance is read.
func (e *ObjectTable) ProvOf(s *State, obj int) Prov {
	prov := e.Objects[obj].DefaultProv
	if p, ok := s.Prov[obj]; ok && p != 0 {
		prov = p
	}
	var weakProv map[int]Prov
	if writers := s.WeakProv[e.Objects[obj].TypeKey]; writers != nil {
		weakProv = writers.Writers
	}
	for writer, written := range weakProv {
		if writer == obj {
			continue
		}
		if !e.Objects[writer].MayAliasClass() &&
			!e.Objects[obj].MayAliasClass() {
			continue
		}
		prov |= written
	}
	return prov
}

// OwnProvOf is the provenance of obj in s Without the weak
// writes of its aliases: what a strong update replaces, keeping
// what it keeps of the object's own state.
func (e *ObjectTable) OwnProvOf(s *State, obj int) Prov {
	if p, ok := s.Prov[obj]; ok && p != 0 {
		return p
	}
	return e.Objects[obj].DefaultProv
}

// InitialCellValue is what a cell holds before any store the
// analysis saw, for a path join: an unknown value for an unknown
// or global object, and bottom for a site, whose absence on a
// path is the path where it was not made.
func (e *ObjectTable) InitialCellValue(cell Cell) Value {
	if v, ok := e.initialCells[cell]; ok {
		return v
	}
	v := e.unknownInitialCellValueUncached(cell)
	if e.CellTypes[cell] == nil {
		// The cell's type is not recorded yet; what it holds
		// is asked again once a store or load names it.
		return v
	}
	if e.initialCells == nil {
		e.initialCells = make(map[Cell]Value)
	}
	e.initialCells[cell] = v
	return v
}

func (e *ObjectTable) unknownInitialCellValueUncached(cell Cell) Value {
	obj := e.Objects[cell.Obj]
	typ := e.CellTypes[cell]
	if typ == nil {
		if obj.Unknown || obj.Global {
			return TokenValue(TokenUnknown)
		}
		return BottomValue()
	}
	if obj.Unknown || obj.Global {
		return e.MaterializedValue(typ, cell)
	}
	return BottomValue()
}

// unknownInitialProv is the provenance an object holds before any
// write the analysis saw, for a path join, as
// InitialCellValue says of a cell.
//
//declscope:shared // the state join reads initial provenance
func (e *ObjectTable) unknownInitialProv(obj int) Prov {
	object := e.Objects[obj]
	if object.Unknown || object.Global {
		return object.DefaultProv
	}
	return 0
}

// IsSyncPool reports whether t is sync.Pool or a pointer to one.
func IsSyncPool(t types.Type) bool {
	if ptr, isPtr := types.Unalias(t).Underlying().(*types.Pointer); isPtr {
		t = ptr.Elem()
	}
	named, isNamed := types.Unalias(t).(*types.Named)
	return isNamed && named.Obj().Pkg() != nil &&
		named.Obj().Pkg().Path() == "sync" && named.Obj().Name() == "Pool"
}

// RetypeValue is val read as a value of type typ, after a
// conversion or a type assertion. A token whose object is of typ,
// or of a type assignable to typ as an event is to an interface it
// implements, or of a type with the same underlying type as typ
// (a defined Logger converted back to Logger is the same value),
// keeps its object. Any other token — an interface origin
// asserted to a pointer type, a pointer converted to a type of
// a different underlying — is replaced by the unknown
// object of this instruction and typ, so may-alias is only ever
// between objects of one type and a weak write is never keyed by a
// type the object is not of.
func (e *ObjectTable) RetypeValue(val Value, typ types.Type, unknown func() Value) Value {
	if len(val.Points.Tokens) == 0 {
		// A value of an irrelevant type holds no token, but
		// boxed in an interface it is a value the nil check
		// reads: an error returned as a concrete pointer on
		// one path and nil on another joined to nil alone,
		// and the error branch was unreachable. Read as a
		// relevant nil-able type, it is unknown.
		if !val.IsBottom() && len(val.Fields) == 0 && e.RelevantType(typ) {
			switch typ.Underlying().(type) {
			case *types.Interface, *types.Pointer, *types.Slice,
				*types.Map, *types.Chan, *types.Signature:
				return unknown()
			}
		}
		return val
	}
	if IsComposite(typ) {
		return val
	}
	out := Value{Fresh: val.Fresh, Fields: val.Fields}
	for _, t := range val.Points.Tokens {
		switch {
		case t == TokenNil:
			out.AddToken(t)
		case t == TokenUnknown:
			out.JoinInto(unknown())
		case types.Identical(e.Objects[t].Typ, typ) ||
			types.AssignableTo(e.Objects[t].Typ, typ) ||
			types.Identical(e.Objects[t].Typ.Underlying(), typ.Underlying()):
			out.AddToken(t)
		default:
			out.JoinInto(unknown())
		}
	}
	return out
}
