//go:build leanmodel

// The names here serve every test that holds the chain's gates to the Lean
// model in proof/. Each test lives in the namespace of what it tests
// (lean_verdict_test.go joins verdict, and so on), so what they all read is
// package-wide. The tests need the model binary that internal/leanmodel runs.
//
//declscope:shared // every lean_*_test.go file names the model's constants by these

package chain

// The names of verdict, zerologapi.Type and zerologapi.Kind in
// proof/Main.lean, in the order of their constants.
var (
	leanVerdicts = []string{"neutral", "yes", "no"}
	leanTypes    = []string{"none", "event", "logger", "context"}
	leanKinds    = []string{"other", "source", "handoff", "chain", "terminator", "directLog", "inPlaceUpdate", "nil"}
)
