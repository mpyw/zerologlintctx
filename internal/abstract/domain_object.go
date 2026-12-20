// Abstract objects, cells and weak-write keys.
//
//declscope:namespace domain
package abstract

import (
	"go/types"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// domainObjectKind is what an abstract object stands for.
//
//declscope:shared // the abstract domain, read by every other stage
type domainObjectKind int

//declscope:shared // the abstract domain, read by every other stage
const (
	domainObjectCell domainObjectKind = iota // an allocation, a slice, map or channel, a composite
	domainObjectEvent
	domainObjectLogger
	domainObjectContext
	domainObjectFunc
	domainObjectAddr // the address of a field or element cell of another domainObject
	domainObjectUnknown
)

// domainObject is an abstract object: the concrete objects one allocation
// site makes, the unknown object of one origin, a global, or the
// address of a cell. Two different objects of one type may alias
// when at least one of them is unknown, a global counting as
// unknown; two sites never do. A write to one weak-writes the
// cells and provenance of the others it may alias, kept by writer
// in the state (domainWeakKey), and a load or a provenance read
// joins them.
//
//declscope:shared // the abstract domain, read by every other stage
type domainObject struct {
	kind domainObjectKind
	typ  types.Type
	// typeKey names typ with package paths, for may-alias and the
	// weak writes kept by type.
	typeKey string
	fn      *ssa.Function // for domainObjectFunc
	// siteFn is the function its site or origin is in, or nil for a
	// global and the generic unknown object of a type. A site of
	// another function summarizes the instances other calls made.
	siteFn  *ssa.Function
	loop    bool // its site is in a loop, or it summarizes many cells
	unknown bool // the unknown object of one origin
	global  bool
	// single reports whether an unknown object is one concrete
	// instance for the whole run, as a parameter is: a store
	// through it overwrites that instance's cell, and the weak
	// writes cover its aliases. An origin that summarizes many
	// instances is not single, and a strong update on it needs
	// the site conditions.
	single bool
	// depth is how many materialized cells an unknown origin is
	// from the parameter, global or call it started at. Past a
	// small depth a materialized origin is the generic unknown
	// object, so p = p.next in a loop does not make a new origin
	// per iteration.
	depth       int
	generic     bool   // the generic unknown object of its type
	addrBase    int    // for domainObjectAddr: the domainObject whose cell it addresses
	addrPath    string // for domainObjectAddr: the cell path in addrBase
	defaultProv domainProv
}

// domainMayAliasClass reports whether o is of unknown class for
// may-alias: an unknown object, or a global a parameter may point
// at.
//
//declscope:shared // the abstract domain, read by every other stage
func (o domainObject) domainMayAliasClass() bool {
	return o.unknown || o.global
}

// domainCell is a place that holds an abstract value: a field or element
// of an abstract object, at a path of field and index selections.
// The empty path is what a pointer points to; a path with a "*"
// element is a summary cell (a computed index, a map value, a
// channel element).
//
//declscope:shared // the abstract domain, read by every other stage
type domainCell struct {
	obj  int
	path string
}

// isSummary reports whether c is a summary cell, standing for many
// concrete cells.
//
//declscope:shared // the abstract domain, read by every other stage
func (c domainCell) isSummary() bool {
	return strings.Contains(c.path, "*")
}

// domainFieldPath extends path by one selection.
//
//declscope:shared // the abstract domain, read by every other stage
func domainFieldPath(path string, sel string) string {
	if path == "" {
		return sel
	}
	return path + "." + sel
}

// domainWeakKey names the cells a weak write reaches: the same path
// in every object of one type. The writes are kept by writer
// object, so a load joins every writer but its own object, and a
// known-site writer only when the cell read is an unknown object's:
// that is the may-alias fan-out with the unmaterialized alias cells
// left unmaterialized, and nothing dropped.
//
//declscope:shared // the abstract domain, read by every other stage
type domainWeakKey struct {
	typeKey string
	path    string
}
