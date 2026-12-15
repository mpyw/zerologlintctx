//go:build leanmodel

// The test here holds zerologapi.go's Classify to the Lean port of zerolog,
// so it joins the namespace of zerologapi_test.go, which tests the same.
//
//declscope:namespace zerologapi

package zerologapi_test

import (
	"encoding/json"
	"go/types"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"testing"

	"golang.org/x/tools/go/packages"

	"github.com/mpyw/zerologlintctx/internal/leanmodel"
	"github.com/mpyw/zerologlintctx/internal/zerologapi"
)

// The zerolog the Lean port was read from: proof/ZerologLintCtx/Zerolog.lean
// cites its files and lines. testdata/zerolog pins it.
const portedZerolog = "v1.35.1"

var (
	// The names of Type, Kind and Sources in proof/Main.lean, in the order
	// of their constants.
	typeNames = []string{"none", "event", "logger", "context"}
	kindNames = []string{"other", "source", "handoff", "chain", "terminator", "directLog", "inPlaceUpdate"}
)

// portedEntry is an entry of the Lean port, with what Classify must answer
// for it.
type portedEntry struct {
	Pkg    string `json:"pkg"`
	Recv   string `json:"recv"`
	Name   string `json:"name"`
	Src    string `json:"src"`
	Result string `json:"result"`
	Effect string `json:"effect"`
	Kind   string `json:"kind"`
	Keeps  int    `json:"keeps"`
	Same   bool   `json:"same"`
	Source int    `json:"source"`
}

// declared is a function or method of zerolog or zerolog/log, as the loaded
// package declares it.
type declared struct {
	fn   *types.Func
	pkg  string // "zerolog" or "log"
	recv string // the receiver's type: "event", "logger" or "context"; "none" for a function; "other" for a method of another type
	src  string // file:line under the module's directory
}

type declKey struct{ pkg, recv, name string }

// knownGaps lists what Classify answers where the Lean port says otherwise, which
// the analyzer takes and the port records. Each must still differ from the
// port, or the row is stale.
var knownGaps = map[declKey]struct {
	got    zerologapi.Method
	reason string
}{
	// zerologapi.go: "LIMITATION: tracing does not follow it back to c"
	{"zerolog", "context", "CreateDict"}: {
		got: zerologapi.Method{
			Kind: zerologapi.KindOther, Recv: zerologapi.TypeContext, Result: zerologapi.TypeEvent,
			Keeps: zerologapi.AllSources,
		},
		reason: "context.go:41 makes an event with c.l.ctx, a handoff; Classify follows none. " +
			"The event is for Context.Dict, which writes it into the Logger's fields, so no terminator is called on it",
	},
	// zerologapi.go: "Every method of Event that returns an event returns e, except Event.CreateDict"
	{"zerolog", "event", "Discard"}: {
		got: zerologapi.Method{
			Kind: zerologapi.KindChain, Recv: zerologapi.TypeEvent, Result: zerologapi.TypeEvent,
			Keeps: zerologapi.AllSources, SameAsRecv: true,
		},
		reason: "event.go:103 returns nil, not e. Classify takes it for a method that returns e. " +
			"The event is disabled, so the chain logs nothing, whatever it is taken for",
	},
}

func TestLibraryModelAgreesWithLean(t *testing.T) {
	ported := askCatalog(t)
	decls := loadZerolog(t)

	byKey := make(map[declKey]portedEntry, len(ported))
	for _, e := range ported {
		byKey[declKey{e.Pkg, e.Recv, e.Name}] = e
	}

	compared := map[string]int{}   // by the effect the port reads
	perPackage := map[string]int{} // by package
	var silent int                 // declared, not in the port, and Classify says other
	var gaps int
	for key, d := range decls {
		e, inPort := byKey[key]
		got := zerologapi.Classify(d.fn)
		switch {
		case !inPort && d.recv != "none" && d.recv != "other":
			t.Errorf("%s.%s.%s is a method of the chain, but the port doesn't have it: read %s in zerolog %s, and add it to proof/ZerologLintCtx/Zerolog.lean",
				key.pkg, key.recv, key.name, d.src, portedZerolog)
		case !inPort && d.recv == "none" && mentionsChain(d.fn):
			t.Errorf("%s.%s makes or takes a value of the chain, but the port doesn't have it: read %s in zerolog %s, and add it to proof/ZerologLintCtx/Zerolog.lean",
				key.pkg, key.name, d.src, portedZerolog)
		case !inPort:
			// Nothing of the chain: Classify must follow nothing of it.
			if got.Kind != zerologapi.KindOther || got.Keeps != 0 || got.Source != 0 || got.SameAsRecv {
				t.Errorf("%s %s is not in the port, so it touches no chain, but Classify answers %+v", key.pkg, d.src, got)
			}
			silent++
			continue
		}
		if !inPort {
			continue
		}
		if e.Src != d.src {
			t.Errorf("%s.%s.%s: the port cites %s, but zerolog %s declares it at %s", key.pkg, key.recv, key.name, e.Src, portedZerolog, d.src)
		}
		if want := resultType(d.fn); want != e.Result {
			t.Errorf("%s: the port says its result is %q, but its signature has %q", d.src, e.Result, want)
		}
		want := e.method()
		if gap, ok := knownGaps[key]; ok {
			gaps++
			if got != gap.got {
				t.Errorf("%s: the known gap %q is stale: Classify answers %+v, not %+v", d.src, gap.reason, got, gap.got)
			}
			if got == want {
				t.Errorf("%s: the known gap %q no longer differs from the port: delete the row", d.src, gap.reason)
			}
		} else if got != want {
			t.Errorf("%s (%s.%s.%s): Classify answers %+v, but zerolog does what the port says: %+v", d.src, key.pkg, key.recv, key.name, got, want)
		}
		compared[e.Effect]++
		perPackage[e.Pkg]++
	}
	for key := range byKey {
		if _, ok := decls[key]; !ok {
			t.Errorf("the port has %s.%s.%s, but zerolog %s doesn't declare it", key.pkg, key.recv, key.name, portedZerolog)
		}
	}

	// An effect that is never compared against zerolog is not tested.
	floors := map[string]int{
		"writes": 4, "logsDirectly": 6, "returnsSelf": 60, "copiesSlot": 70, "setsSlot": 2,
		"dropsSlot": 1, "returnsStored": 2, "emptySlot": 3, "fromGlobal": 15, "returnsNil": 1,
		"updatesInPlace": 1, "unrelated": 7,
	}
	for effect, floor := range floors {
		if compared[effect] < floor {
			t.Errorf("only %d entries of effect %s were compared, want at least %d", compared[effect], effect, floor)
		}
	}
	if perPackage["zerolog"] < 160 || perPackage["log"] < 18 {
		t.Errorf("compared %v entries per package, want at least 160 of zerolog and 18 of log", perPackage)
	}
	if silent < 50 {
		t.Errorf("only %d declarations outside the port were held to Classify's silence, want at least 50", silent)
	}
	if gaps != len(knownGaps) {
		t.Errorf("%d known gaps were reached, want %d", gaps, len(knownGaps))
	}
}

// method returns what the port expects Classify to answer.
func (e portedEntry) method() zerologapi.Method {
	return zerologapi.Method{
		Kind:       zerologapi.Kind(slices.Index(kindNames, e.Kind)),
		Recv:       zerologapi.Type(slices.Index(typeNames, e.Recv)),
		Result:     zerologapi.Type(slices.Index(typeNames, e.Result)),
		Keeps:      zerologapi.Sources(e.Keeps),
		SameAsRecv: e.Same,
		Source:     zerologapi.Sources(e.Source),
	}
}

// askCatalog returns the Lean port.
func askCatalog(t *testing.T) []portedEntry {
	t.Helper()
	answers := leanmodel.Ask(t, []map[string]any{{"fn": "catalog"}})
	var entries []portedEntry
	if err := json.Unmarshal(answers[0], &entries); err != nil {
		t.Fatal(err)
	}
	return entries
}

// loadZerolog type-checks zerolog and zerolog/log from the module cache and
// returns every exported function and method of them.
func loadZerolog(t *testing.T) map[declKey]declared {
	t.Helper()
	cfg := &packages.Config{
		Mode: packages.NeedName | packages.NeedModule | packages.NeedImports | packages.NeedDeps |
			packages.NeedTypes | packages.NeedSyntax | packages.NeedTypesInfo,
		Dir: "testdata/zerolog",
	}
	pkgs, err := packages.Load(cfg, "github.com/rs/zerolog", "github.com/rs/zerolog/log")
	if err != nil {
		t.Fatal(err)
	}
	if len(pkgs) != 2 {
		t.Fatalf("loaded %d packages, want zerolog and zerolog/log", len(pkgs))
	}
	decls := map[declKey]declared{}
	for _, pkg := range pkgs {
		for _, e := range pkg.Errors {
			t.Fatalf("loading %s: %v", pkg.PkgPath, e)
		}
		if pkg.Module == nil || pkg.Module.Version != portedZerolog {
			t.Fatalf("%s is from %v, but the Lean port was read from zerolog %s: read what changed, and update proof/ZerologLintCtx/Zerolog.lean and portedZerolog",
				pkg.PkgPath, pkg.Module, portedZerolog)
		}
		short := strings.TrimPrefix(strings.TrimPrefix(pkg.PkgPath, "github.com/rs/zerolog"), "/")
		if short == "" {
			short = "zerolog"
		}
		add := func(fn *types.Func, recv string) {
			pos := pkg.Fset.Position(fn.Pos())
			rel, err := filepath.Rel(pkg.Module.Dir, pos.Filename)
			if err != nil {
				t.Fatal(err)
			}
			decls[declKey{short, recv, fn.Name()}] = declared{
				fn: fn, pkg: short, recv: recv,
				src: filepath.ToSlash(rel) + ":" + strconv.Itoa(pos.Line),
			}
		}
		scope := pkg.Types.Scope()
		for _, name := range scope.Names() {
			switch obj := scope.Lookup(name).(type) {
			case *types.Func:
				if obj.Exported() {
					add(obj, "none")
				}
			case *types.TypeName:
				named, ok := obj.Type().(*types.Named)
				if !ok {
					continue
				}
				recv := chainTypeName(named)
				if recv == "none" {
					recv = "other"
				}
				for m := range named.Methods() {
					if m.Exported() {
						add(m, recv)
					}
				}
			}
		}
	}
	return decls
}

// chainTypeName returns "event", "logger" or "context" for the zerolog type
// t is, through a pointer, and "none" otherwise.
func chainTypeName(t types.Type) string {
	if ptr, ok := t.(*types.Pointer); ok {
		t = ptr.Elem()
	}
	named, ok := t.(*types.Named)
	if !ok || named.Obj().Pkg() == nil || named.Obj().Pkg().Path() != "github.com/rs/zerolog" {
		return "none"
	}
	switch named.Obj().Name() {
	case "Event":
		return "event"
	case "Logger":
		return "logger"
	case "Context":
		return "context"
	}
	return "none"
}

// resultType returns the chain type of the only result of fn, or "none".
func resultType(fn *types.Func) string {
	results := fn.Signature().Results()
	if results.Len() != 1 {
		return "none"
	}
	return chainTypeName(results.At(0).Type())
}

// mentionsChain reports whether fn takes or returns a value of the chain, or
// a context.Context.
func mentionsChain(fn *types.Func) bool {
	sig := fn.Signature()
	for v := range sig.Params().Variables() {
		if isChainOrContext(v.Type()) {
			return true
		}
	}
	for v := range sig.Results().Variables() {
		if isChainOrContext(v.Type()) {
			return true
		}
	}
	return false
}

func isChainOrContext(t types.Type) bool {
	if chainTypeName(t) != "none" {
		return true
	}
	if ptr, ok := t.(*types.Pointer); ok {
		t = ptr.Elem()
	}
	named, ok := t.(*types.Named)
	return ok && named.Obj().Pkg() != nil && named.Obj().Pkg().Path() == "context" && named.Obj().Name() == "Context"
}
