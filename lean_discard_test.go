//go:build leanmodel

// The programs with Event.Discard, which returns nil (#406), and their shapes,
// so the file joins lean_program_test.go's namespace.
//
//declscope:namespace program

package zerologlintctx_test

import "testing"

// TestDiscardAgreesWithLean holds the analyzer to the Lean model on programs
// whose chain calls may be Event.Discard. Its result is a nil event: neutral
// as an edge of a Phi, and yes where a method is called on it.
func TestDiscardAgreesWithLean(t *testing.T) {
	setExportCatalog(t)
	shapes := checkPrograms(t, 600, 41, genOptions{discard: true}, false)
	requireProgramFloors(t, shapes, map[string]int{
		"programs": 600, "terminators": 2700,
		"terminator yes": 560, "terminator neutral": 90, "terminator no": 1800,
		"Discard on a Phi edge": 70, "chain call on a Discard": 50,
	})
}

// programDiscardShapes counts the calls of Event.Discard that are an edge of
// a Phi, and those that a method is called on.
func programDiscardShapes(shapes map[string]int, res *programResult) {
	discard, ok := exportCatalogIndex("zerolog", "event", "Discard")
	if !ok {
		return
	}
	ir := res.ir
	isDiscard := func(x int) bool { return ir.Ops[x].Op == "call" && ir.Ops[x].Entry == discard }
	has := map[string]bool{}
	for _, op := range ir.Ops {
		switch op.Op {
		case "phi":
			for _, e := range op.Edges {
				if isDiscard(e) {
					has["Discard on a Phi edge"] = true
				}
			}
		case "call":
			if op.Recv != nil && isDiscard(*op.Recv) {
				has["chain call on a Discard"] = true
			}
		}
	}
	for name := range has {
		shapes[name]++
	}
}
