//go:build leanmodel

// Package leanmodel runs the Lean model of the analyzer, proof/Main.lean,
// for the differential tests that hold the Go code to it.
//
// It builds with the leanmodel tag, as the tests that use it do, so that
// coverage of the analyzer does not count it. They need ZLC_LEAN_MODEL set
// to the built zlcmodel binary. Under the tag a missing binary fails the
// test: a differential test that skips proves nothing.
package leanmodel

import (
	"bufio"
	"bytes"
	"encoding/json"
	"fmt"
	"os"
	"os/exec"
	"runtime"
	"sync"
	"testing"
)

// Ask sends each request to the Lean model and returns its answers, in
// order. A request is a JSON object with "fn" naming the model's function.
// The requests are independent, so Ask splits them over a zlcmodel process
// per CPU.
func Ask(t *testing.T, requests []map[string]any) []json.RawMessage {
	t.Helper()
	bin := os.Getenv("ZLC_LEAN_MODEL")
	if bin == "" {
		t.Fatal("ZLC_LEAN_MODEL is not set: build it with `lake build` in proof/ and set it to proof/.lake/build/bin/zlcmodel")
	}
	lines := make([][]byte, len(requests))
	for i, r := range requests {
		line, err := json.Marshal(r)
		if err != nil {
			t.Fatal(err)
		}
		lines[i] = line
	}

	procs := min(runtime.GOMAXPROCS(0), (len(lines)+minPerProcess-1)/minPerProcess)
	answers := make([][]json.RawMessage, procs)
	errs := make([]error, procs)
	var wg sync.WaitGroup
	for k := range procs {
		lo, hi := k*len(lines)/procs, (k+1)*len(lines)/procs
		wg.Go(func() { answers[k], errs[k] = run(bin, lines[lo:hi]) })
	}
	wg.Wait()
	var all []json.RawMessage
	for k := range procs {
		if errs[k] != nil {
			t.Fatal(errs[k])
		}
		all = append(all, answers[k]...)
	}
	if len(all) != len(requests) {
		t.Fatalf("the Lean model answered %d of %d requests", len(all), len(requests))
	}
	return all
}

// minPerProcess is the fewest requests worth a zlcmodel process of their own.
const minPerProcess = 16

// run sends lines to one zlcmodel process and returns its answers, in order.
func run(bin string, lines [][]byte) ([]json.RawMessage, error) {
	var in bytes.Buffer
	for _, line := range lines {
		in.Write(line)
		in.WriteByte('\n')
	}
	cmd := exec.Command(bin)
	cmd.Stdin = &in
	cmd.Stderr = os.Stderr
	out, err := cmd.Output()
	if err != nil {
		return nil, fmt.Errorf("the Lean model failed: %w", err)
	}
	var answers []json.RawMessage
	sc := bufio.NewScanner(bytes.NewReader(out))
	sc.Buffer(nil, 1<<24)
	for sc.Scan() {
		line := json.RawMessage(append([]byte(nil), sc.Bytes()...))
		var failed struct {
			Error *string `json:"error"`
		}
		if json.Unmarshal(line, &failed) == nil && failed.Error != nil {
			return nil, fmt.Errorf("the Lean model refused a request: %s", *failed.Error)
		}
		answers = append(answers, line)
	}
	return answers, sc.Err()
}
