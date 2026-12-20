// Types of the domain: relevance, composites, unknown and zero values.
//
//declscope:namespace domain
package abstract

import (
	"fmt"
	"go/types"
	"strconv"

	"golang.org/x/tools/go/ssa"

	"github.com/mpyw/zerologlintctx/internal/zerologapi"
)

// domainRelevantType reports whether a value of type t may carry
// what the verdict reads: a zerolog value, a context, a func value
// whose summary writes, an interface that may hold any of those,
// or a composite or container that may hold a relevant value.
// The state holds no token, cell, weak write or provenance for an
// irrelevant type (the relevance slicing of docs/REDESIGN.md,
// step 5); a basic value is kept only as a constant.
//
//declscope:shared // the abstract domain, read by every other stage
func (e *fixpointEngine) domainRelevantType(t types.Type) bool {
	if t == nil {
		return false
	}
	if v, ok := e.relevantTypes[t]; ok {
		return v
	}
	v, tainted := e.domainRelevantTypeIn(t, make(map[types.Type]bool))
	if !tainted {
		if e.relevantTypes == nil {
			e.relevantTypes = make(map[types.Type]bool)
		}
		e.relevantTypes[t] = v
	}
	return v
}

// domainRelevantTypeIn is domainRelevantType under the types
// already being decided in active: a cycle through a recursive
// type contributes nothing by itself, and a result that depended
// on that is tainted and not cached, since the ancestor may yet
// turn out relevant through another field.
func (e *fixpointEngine) domainRelevantTypeIn(t types.Type, active map[types.Type]bool) (bool, bool) {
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
			v, tt := e.domainRelevantTypeIn(ft, active)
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
		return e.domainRelevantTypeIn(u.Elem(), active)
	case *types.Slice:
		return e.domainRelevantTypeIn(u.Elem(), active)
	case *types.Map:
		return e.domainRelevantTypeIn(u.Elem(), active)
	case *types.Chan:
		return e.domainRelevantTypeIn(u.Elem(), active)
	case *types.Array:
		return e.domainRelevantTypeIn(u.Elem(), active)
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

// domainBasicType reports whether t is a basic type whose value
// the state keeps as a constant, for branch and index folding.
//
//declscope:shared // the abstract domain, read by every other stage
func domainBasicType(t types.Type) bool {
	if t == nil {
		return false
	}
	basic, ok := t.Underlying().(*types.Basic)
	return ok && basic.Kind() != types.UnsafePointer
}

// domainKeepType reports whether the state holds a value of type
// t at all: a relevant type, or a basic type as a constant.
//
//declscope:shared // the abstract domain, read by every other stage
func (e *fixpointEngine) domainKeepType(t types.Type) bool {
	return domainBasicType(t) || e.domainRelevantType(t)
}

// domainTypeString names a type with package paths, for unknown
// objects, cached by type in the engine.
//
//declscope:shared // the abstract domain, read by every other stage
func (e *fixpointEngine) domainTypeString(t types.Type) string {
	if s, ok := e.typeStrings[t]; ok {
		return s
	}
	s := types.TypeString(t, func(p *types.Package) string { return p.Path() })
	if e.typeStrings == nil {
		e.typeStrings = make(map[types.Type]string)
	}
	e.typeStrings[t] = s
	return s
}

// domainIsComposite reports whether a value of type t is held by its
// fields: a struct or array that is not a zerolog type, or a tuple.
//
//declscope:shared // the abstract domain, read by every other stage
func domainIsComposite(t types.Type) bool {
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

// domainFieldTypes returns the types of the fields of a composite type.
//
//declscope:shared // the abstract domain, read by every other stage
func domainFieldTypes(t types.Type) []types.Type {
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

// domainUnknownValue is a value of type t the analysis cannot see,
// with no origin it can name: the generic unknown object of its
// type, summarizing many instances.
//
//declscope:shared // the abstract domain, read by every other stage
func (e *fixpointEngine) domainUnknownValue(t types.Type) domainValue {
	if t == nil {
		return domainTokenValue(domainTokenUnknown)
	}
	if v, ok := e.unknownValues[t]; ok {
		return v
	}
	v := e.domainUnknownOriginValue(t, "", false, nil)
	if e.unknownValues == nil {
		e.unknownValues = make(map[types.Type]domainValue)
	}
	e.unknownValues[t] = v
	return v
}

// domainUnknownOriginValue is a value of type t from the unknown
// origin origin names, in the function fn: one unknown object of
// that origin and type. single says the origin is one concrete
// instance for the whole run, as a parameter is. An empty origin
// is the generic unknown object of the type. The fields of a
// composite value are origins under it, field by field.
//
//declscope:shared // the abstract domain, read by every other stage
func (e *fixpointEngine) domainUnknownOriginValue(t types.Type, origin string, single bool, fn *ssa.Function) domainValue {
	return e.domainUnknownOriginDepth(t, origin, single, fn, 0)
}

// domainUnknownOriginDepth is domainUnknownOriginValue for an
// origin depth materialized cells from its root.
func (e *fixpointEngine) domainUnknownOriginDepth(t types.Type, origin string, single bool, fn *ssa.Function, depth int) domainValue {
	if t == nil {
		return domainTokenValue(domainTokenUnknown)
	}
	if domainIsComposite(t) {
		v := domainValue{fields: make(map[int]*domainValue)}
		for i, ft := range domainFieldTypes(t) {
			if !e.domainKeepType(ft) {
				continue
			}
			fieldOrigin := ""
			if origin != "" {
				fieldOrigin = origin + "/" + strconv.Itoa(i)
			}
			f := e.domainUnknownOriginDepth(ft, fieldOrigin, single, fn, depth)
			v.fields[i] = &f
		}
		return v
	}
	if !e.domainRelevantType(t) {
		return domainValue{}
	}
	switch t.Underlying().(type) {
	case *types.Pointer, *types.Interface, *types.Slice, *types.Map, *types.Chan:
		v := domainObjectValue(e.originObj(origin, t, single, fn, depth))
		if zerologapi.IsContextType(t) {
			v.fresh = domainOtherOnly
		}
		return v
	case *types.Signature:
		return domainTokenValue(domainTokenUnknown)
	}
	if zerologapi.TypeOf(t) != zerologapi.TypeNone {
		return domainObjectValue(e.originObj(origin, t, single, fn, depth))
	}
	return domainValue{}
}

// domainMaterializedValue is the unknown value a load of cell
// first materializes, for an unknown or global object: the origin
// of that cell, one deeper than its object. Past the depth bound,
// and for the generic unknown object, it is the generic unknown
// object of the type, so a recursive type does not make a new
// origin per load in a loop.
//
//declscope:shared // the abstract domain, read by every other stage
func (e *fixpointEngine) domainMaterializedValue(t types.Type, cell domainCell) domainValue {
	obj := e.objects[cell.obj]
	if obj.depth >= 2 || obj.generic {
		return e.domainUnknownValue(t)
	}
	return e.domainUnknownOriginDepth(t,
		fmt.Sprintf("cell:%d:%s", cell.obj, cell.path), false, nil, obj.depth+1)
}

// domainZeroValue is the zero value of type t. A zerolog value in it holds
// the domainObject site (the cell it sits in, or its address), whose
// provenance is none; site is -1 when there is none, and the value
// is then unknown.
//
//declscope:shared // the abstract domain, read by every other stage
func (e *fixpointEngine) domainZeroValue(t types.Type, site int) domainValue {
	if t == nil {
		return domainValue{}
	}
	if zerologapi.TypeOf(t) != zerologapi.TypeNone {
		// A *Logger or *Event zero is nil; a Logger or Context zero
		// is a value with no context.
		if _, isPtr := types.Unalias(t).Underlying().(*types.Pointer); isPtr {
			return domainTokenValue(domainTokenNil)
		}
		if site < 0 {
			return e.domainUnknownValue(t)
		}
		return domainObjectValue(site)
	}
	if domainIsComposite(t) {
		v := domainValue{fields: make(map[int]*domainValue)}
		for i, ft := range domainFieldTypes(t) {
			if !e.domainKeepType(ft) {
				continue
			}
			fsite := -1
			if site >= 0 {
				fsite = e.addrObj(site, strconv.Itoa(i), ft)
			}
			f := e.domainZeroValue(ft, fsite)
			v.fields[i] = &f
		}
		return v
	}
	if !e.domainRelevantType(t) {
		return domainValue{}
	}
	switch t.Underlying().(type) {
	case *types.Pointer, *types.Interface, *types.Signature,
		*types.Slice, *types.Map, *types.Chan:
		v := domainTokenValue(domainTokenNil)
		if zerologapi.IsContextType(t) {
			v.fresh = domainOtherOnly
		}
		return v
	}
	return domainValue{}
}

// domainSiteKey names an instruction as an allocation site.
//
//declscope:shared // the abstract domain, read by every other stage
func domainSiteKey(instr ssa.Instruction) string {
	return fmt.Sprintf("site:%p", instr)
}
