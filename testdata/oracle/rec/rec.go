// Package rec records, for each terminator that the oracle's programs run,
// whether the event it logs carries the context of the run. TestOracle
// (oracle_test.go) copies it into the module it builds the programs in.
package rec

import (
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"runtime"
	"sync"
	"time"

	"github.com/rs/zerolog"
	"github.com/rs/zerolog/log"
)

// key marks the context of a run. An event logged with any other context,
// or with none, lost it.
type key struct{}

// Site is what the runs logged at one terminator.
type Site struct {
	With    int `json:"with"`
	Without int `json:"without"`
	// Panic counts the events logged without the context by a deferred call
	// that a panic ran. The analyzer checks a deferred call at the returns
	// only (the known limitation "Panics").
	Panic int `json:"panic"`
	// WithBy and WithoutBy are With and Without for each value of the
	// conditions: bit i of the index is Ci (Inputs).
	WithBy    [8]int `json:"withBy"`
	WithoutBy [8]int `json:"withoutBy"`
	// Lost is the first input that logged without the context, not counting
	// a panic.
	Lost string `json:"lost,omitempty"`
}

var (
	mu    sync.Mutex
	sites = map[string]*Site{}
	input string
	conds int // the conditions of input, as an index of Site.WithBy
)

// Hook records each event at the terminator its message names.
type Hook struct{}

// Run implements zerolog.Hook.
func (Hook) Run(e *zerolog.Event, _ zerolog.Level, msg string) {
	with := e.GetCtx().Value(key{}) != nil
	inPanic := panicking()
	mu.Lock()
	s := sites[msg]
	if s == nil {
		s = &Site{}
		sites[msg] = s
	}
	switch {
	case with:
		s.With++
		s.WithBy[conds]++
	case inPanic:
		s.Panic++
	default:
		s.Without++
		s.WithoutBy[conds]++
		if s.Lost == "" {
			s.Lost = input
		}
	}
	mu.Unlock()
}

// panicking tells whether a panic runs the caller, as a deferred call.
func panicking() bool {
	pcs := make([]uintptr, 128)
	frames := runtime.CallersFrames(pcs[:runtime.Callers(2, pcs)])
	for {
		f, more := frames.Next()
		if f.Function == "runtime.gopanic" {
			return true
		}
		if !more {
			return false
		}
	}
}

// Context is the context of every run. The Logger in it carries it, as the
// analyzer takes a Logger from zerolog.Ctx(ctx) to do (zerologapi.SourceStored).
func Context() context.Context {
	base := context.WithValue(context.Background(), key{}, true)
	l := zerolog.New(io.Discard).Hook(Hook{}).With().Ctx(base).Logger()
	return l.WithContext(base)
}

// The global logger and the one zerolog.Ctx gives for a context without a
// Logger log through the hook, without the context.
func init() {
	log.Logger = zerolog.New(io.Discard).Hook(Hook{})
	l := zerolog.New(io.Discard).Hook(Hook{})
	zerolog.DefaultContextLogger = &l
}

// Input is what a run passes to the program's function: its conditions, the
// count of runs of a loop on a condition, n and m, and which holder q is.
type Input struct {
	C0, C1, C2 bool
	Loops      int
	N, M       int
	Q          int
}

// conds is the conditions as a number: bit i is Ci, as Inputs counts them.
func (in Input) conds() int {
	n := 0
	for i, c := range []bool{in.C0, in.C1, in.C2} {
		if c {
			n |= 1 << i
		}
	}
	return n
}

// Inputs is every Input with N, M and Q drawn from ns, ms and qs.
func Inputs(ns, ms, qs []int) []Input {
	var out []Input
	for c := range 8 {
		for loops := 1; loops <= 3; loops++ {
			for _, n := range ns {
				for _, m := range ms {
					for _, q := range qs {
						out = append(out, Input{c&1 != 0, c&2 != 0, c&4 != 0, loops, n, m, q})
					}
				}
			}
		}
	}
	return out
}

// Held is what a holder the caller passes holds: nothing for q 0, events and
// a Logger with the context for q 1, and without it for q 2.
func Held(ctx context.Context, q int) (*zerolog.Event, *zerolog.Event, zerolog.Logger) {
	l := zerolog.New(io.Discard).Hook(Hook{})
	switch q {
	case 0:
		return nil, nil, zerolog.Nop()
	case 1:
		l = l.With().Ctx(ctx).Logger()
	}
	return l.Info(), l.Warn(), l
}

// Program is a generated function to run, on each of its inputs.
type Program struct {
	Run    func(context.Context, Input)
	Inputs []Input
}

// Main runs each program on each of its inputs, and writes what each
// terminator logged as JSON to w.
//
// A goroutine that a program starts runs where the program waits for it,
// once the function returns: one thread runs them all.
func Main(w io.Writer, programs []Program) error {
	runtime.GOMAXPROCS(1)
	ctx := Context()
	base := runtime.NumGoroutine()
	for i, p := range programs {
		for _, in := range p.Inputs {
			b, err := json.Marshal(in)
			if err != nil {
				return err
			}
			mu.Lock()
			input, conds = string(b), in.conds()
			mu.Unlock()
			run(ctx, p.Run, in)
			if err := wait(base); err != nil {
				return fmt.Errorf("program %d, input %s: %w", i, b, err)
			}
		}
	}
	return json.NewEncoder(w).Encode(sites)
}

// run runs a program once. A panic ends the run, as it would end the caller.
func run(ctx context.Context, f func(context.Context, Input), in Input) {
	defer func() { _ = recover() }()
	f(ctx, in)
}

// wait waits for the goroutines that a run started to end, so that what they
// log counts for it.
func wait(base int) error {
	deadline := time.Now().Add(5 * time.Second)
	for runtime.NumGoroutine() > base {
		if time.Now().After(deadline) {
			return errors.New("a goroutine it started still runs after 5s")
		}
		runtime.Gosched()
	}
	return nil
}
