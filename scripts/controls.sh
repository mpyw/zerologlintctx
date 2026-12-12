#!/usr/bin/env bash
# Seeds known bugs one at a time and requires a check to catch each one.
# A check that still passes with its bug seeded proves nothing, so this
# fails when one does, or when a bug no longer applies to the code.
#
# It runs the tests, which load zerolog's code from the module cache. Run it
# where that is allowed (see AGENTS.md). It needs the Lean model built:
# cd proof && lake build.

set -uo pipefail
cd "$(dirname "$0")/.."

export ZLC_LEAN_MODEL="$PWD/proof/.lake/build/bin/zlcmodel"
failed=0
total=0

# control [--lean] <name> <file> <perl substitution> <command that must fail>
#
# With --lean, the bug is in the Lean model. zlcmodel is built with it,
# and the bug must still build, so that the command catches it, not lake
# build. Then zlcmodel is built again from the restored file, so that
# later controls run the real model.
control() {
    local lean=false
    if [ "$1" = --lean ]; then
        lean=true
        shift
    fi
    local name="$1" file="$2" subst="$3"
    shift 3
    total=$((total + 1))
    if [ ! -f "$file" ]; then
        echo "BROKEN $name: no file $file"
        failed=1
        return
    fi
    local backup
    backup=$(mktemp)
    cp "$file" "$backup"
    perl -0pi -e "$subst" "$file"
    if cmp -s "$file" "$backup"; then
        echo "INCONCLUSIVE $name: the bug no longer applies to $file"
        failed=1
    elif $lean && ! rebuild_lean; then
        echo "BROKEN $name: the Lean model doesn't build with the bug, so lake build catches it, not the check"
        failed=1
    elif "$@" >/dev/null 2>&1; then
        echo "MISSED $name: the check passed with the bug seeded"
        failed=1
    else
        echo "caught $name"
    fi
    cp "$backup" "$file"
    rm -f "$backup"
    if $lean && ! rebuild_lean; then
        echo "BROKEN $name: the Lean model doesn't build once $file is restored"
        failed=1
    fi
}

rebuild_lean() { (cd proof && lake build zlcmodel >/dev/null 2>&1); }

# The verdict merge: verdict.go against Verdict.all, some and or.
control "all goes on past a no" internal/chain/verdict.go \
    's/case no:\n\t\t\treturn no/case no:\n\t\t\tresult = no/' \
    go test -tags leanmodel -count=1 -run TestVerdictMergeAgreesWithLean ./internal/chain
control "some goes on past a yes" internal/chain/verdict.go \
    's/case yes:\n\t\t\treturn yes/case yes:\n\t\t\tresult = yes/' \
    go test -tags leanmodel -count=1 -run TestVerdictMergeAgreesWithLean ./internal/chain
control "or merges the way all does" internal/chain/verdict.go \
    's/return some\(slices\.Values\(\[\]verdict\{v, next\(\)\}\)\)/return all(slices.Values([]verdict{v, next()}))/' \
    go test -tags leanmodel -count=1 -run TestVerdictMergeAgreesWithLean ./internal/chain
control "a neutral source counts as a yes" internal/chain/verdict.go \
    's/case yes:\n\t\t\tresult = yes/case yes, neutral:\n\t\t\tresult = yes/' \
    go test -tags leanmodel -count=1 -run TestVerdictMergeAgreesWithLean ./internal/chain

# The trace in progress: memo.go against Cycle.lean.
control "a value in progress is a no" internal/chain/memo.go \
    's/case e\.active:\n\t\t\tm\.low = min\(m\.low, e\.depth\)\n\t\t\treturn neutral/case e.active:\n\t\t\tm.low = min(m.low, e.depth)\n\t\t\treturn no/' \
    go test -tags leanmodel -count=1 -run TestTraceMemoAgreesWithLean ./internal/chain
control "a verdict kept for a frame is used once the frame is gone" internal/chain/memo.go \
    's/case m\.holds\(e\):/case e.depth >= 0:/' \
    go test -tags leanmodel -count=1 -run TestTraceMemoAgreesWithLean ./internal/chain

# The trace state: tracing.go against State.lean.
control "a chain call keeps every source" internal/chain/tracing.go \
    's/\t\t\tst\.accepts &= m\.Keeps\n//' \
    go test -tags leanmodel -count=1 -run TestTraceStateAgreesWithLean ./internal/chain
control "a source counts when it is any source the state accepts" internal/chain/tracing.go \
    's/st\.accepts&m\.Source != 0/st.accepts\&m.Source == m.Source/' \
    go test -tags leanmodel -count=1 -run TestTraceStateAgreesWithLean ./internal/chain
control "a source counts in any state" internal/chain/tracing.go \
    's/return m\.Kind == zerologapi\.KindSource && st\.accepts&m\.Source != 0/return m.Kind == zerologapi.KindSource/' \
    go test -tags leanmodel -count=1 -run TestTraceStateAgreesWithLean ./internal/chain
control "an event is made from a Context, as it is from a Logger" internal/chain/tracing.go \
    's/st\.typ == zerologapi\.TypeEvent && m\.Result == zerologapi\.TypeLogger/st.typ == zerologapi.TypeEvent \&\& m.Result != zerologapi.TypeNone/' \
    go test -tags leanmodel -count=1 -run TestTraceStateAgreesWithLean ./internal/chain

# The analyzer on generated programs: tracing.go against Prog.lean.
control "a nil event on a Phi is a no" internal/chain/tracing.go \
    's/if ssaflow\.IsNilConst\(v\) \{\n\t\treturn neutral/if ssaflow.IsNilConst(v) {\n\t\treturn no/' \
    go test -tags leanmodel -count=1 -run TestProgramAgreesWithLean .
control "a Phi merges with some" internal/chain/tracing.go \
    's/return all\(verdictsOf\(ssaflow\.LiveEdgeValues\(val\)/return some(verdictsOf(ssaflow.LiveEdgeValues(val)/' \
    go test -tags leanmodel -count=1 -run TestProgramAgreesWithLean .
control "a fresh context counts as a context" internal/chain/tracing.go \
    's/return len\(cc\.Args\) > 0 && isFreshContext/return false \&\& isFreshContext/' \
    go test -tags leanmodel -count=1 -run TestProgramAgreesWithLean .
control "a func literal call is its returned parameter only" internal/chain/tracing.go \
    's/found = tr\.traceValue\(result, st\)\.or\(func\(\) verdict \{\n\t+return tr\.traceArgumentReturned\(result, fn, call, st\)\n\t+\}\)/found = tr.traceValue(result, st)/' \
    go test -tags leanmodel -count=1 -run 'TestProgramAgreesWithLean|TestOrCycleAgreesWithLean' .

control "a func literal parameter has context when one call passes it" internal/chain/tracing.go \
    's/return all\(verdictsOf\(calls, func\(call ssa\.CallInstruction\) verdict \{/return some(verdictsOf(calls, func(call ssa.CallInstruction) verdict {/' \
    go test -tags leanmodel -count=1 -run TestProgramAgreesWithLean .

control "a store that writes the place on every run does not end the walk" internal/ssaflow/store.go \
    's/(if cover == coverMay \{\n\t\t\treturn WalkOn\n\t\t\}\n\t\t)return WalkStop/$1return WalkOn/' \
    go test -tags leanmodel -count=1 -run 'TestProgramAgreesWithLean/through_memory' .
control "a store that may write the place ends the walk" internal/ssaflow/store.go \
    's/\t\tif cover == coverMay \{\n\t\t\treturn WalkOn\n\t\t\}\n//' \
    go test -tags leanmodel -count=1 -run 'TestProgramAgreesWithLean/through_memory' .
control "a store to another field or element is one of the values the read sees" internal/ssaflow/place.go \
    's/(case !s\.same\(o\):\n\t\t\treturn )coverNone/$1coverMay/' \
    go test -tags leanmodel -count=1 -run 'TestProgramAgreesWithLean/through_memory' .
control "the declaration of a variable does not end the walk" internal/ssaflow/store.go \
    's/(if in == w\.at\.root \{\n\t\t\t)return WalkStop( \/\/ Its zero value has nothing to trace)/$1return WalkOn$2/' \
    go test -tags leanmodel -count=1 -run 'TestProgramAgreesWithLean/through_memory' .
control "the zero value of a variable is not a nil event" internal/ssaflow/store.go \
    's/(if in == w\.at\.root \{\n\t\t\t)(return WalkStop \/\/ Its zero value has nothing to trace)/$1w.out.unknown = true\n\t\t\t$2/' \
    go test -tags leanmodel -count=1 -run 'TestProgramAgreesWithLean/through_memory' .
control "a path to the entry of the function carries nothing" internal/ssaflow/store.go \
    's/(\tdefault:\n)\t\tw\.out\.unknown = true\n(\t\}\n\}\n\n\/\/ walkOut)/$1$2/' \
    go test -tags leanmodel -count=1 -run 'TestProgramAgreesWithLean/through_memory' .
control "an index that is a parameter is not one value" internal/ssaflow/store.go \
    's/return !ok \|\| !w\.positions\.reaches\(def, def\)/_, _ = def, ok\n\treturn false/' \
    go test -tags leanmodel -count=1 -run 'TestProgramAgreesWithLean/through_memory' .
control "an index that a loop computes again is one value" internal/ssaflow/store.go \
    's/return !ok \|\| !w\.positions\.reaches\(def, def\)/_, _ = def, ok\n\treturn true/' \
    go test -tags leanmodel -count=1 -run 'TestProgramAgreesWithLean/through_memory' .
control "a slice that no store reaches is a nil event" internal/ssaflow/store.go \
    's/\tif r\.isEmpty\(\) \{\n\t\treturn r, false\n\t\}\n\tr\.unknown = r\.unknown \|\| w\.pointer\.unseen/\tr.unknown = r.unknown || w.pointer.unseen/' \
    go test -tags leanmodel -count=1 -run 'TestProgramAgreesWithLean/through_memory' .
control "the stores that reach a read merge with some" internal/chain/tracing.go \
    's/return all\(func\(yield func\(verdict\) bool\) \{\n\t\tfor src := range sources \{/return some(func(yield func(verdict) bool) {\n\t\tfor src := range sources {/' \
    go test -tags leanmodel -count=1 -run 'TestProgramAgreesWithLean/through_memory' .
control "a nil event that is stored is a no" internal/chain/tracing.go \
    's/(\t\treturn tr\.traceValue\(src\.V, st\)\n\t\}\n\treturn tr\.)traceSource\(src\.V, st\)/$1traceValue(src.V, st)/' \
    go test -tags leanmodel -count=1 -run 'TestProgramAgreesWithLean/through_memory' .

# A closure that captures: store.go and resolve.go against the call of a closure
# in Prog.lean (Guards.capturedKnown, atCalls, allCalls).
control "a variable that a closure captures is unknown to it" internal/ssaflow/resolve.go \
    's/if len\(makers\) == 0 \{/if true || len(makers) == 0 {/' \
    go test -tags leanmodel -count=1 -run 'TestProgramAgreesWithLean/through_closures' .
control "a closure that is only called reads what reaches where it is made" internal/ssaflow/store.go \
    's/w\.walkBefore\(call, st\)\n/w.walkBefore(mc, st)\n\t\t\t_ = call\n/' \
    go test -tags leanmodel -count=1 -run 'TestProgramAgreesWithLean/through_closures' .
control "a closure that is called twice reads what reaches the last call only" internal/ssaflow/store.go \
    's/(\t\tfor _, call := range )calls( \{\n\t\t\tw\.walkBefore\(call, st\))/$1calls[len(calls)-1:]$2/' \
    go test -tags leanmodel -count=1 -run 'TestProgramAgreesWithLean/through_closures' .

# The library table: zerologapi.go against Zerolog.lean, on zerolog itself.
control "Logger.Output keeps every source" internal/zerologapi/zerologapi.go \
    's/Kind: KindChain, Recv: TypeLogger, Result: TypeLogger, Keeps: SourceStored,/Kind: KindChain, Recv: TypeLogger, Result: TypeLogger, Keeps: AllSources,/' \
    go test -tags leanmodel -count=1 -run TestLibraryModelAgreesWithLean ./internal/zerologapi
control "Context.Ctx is an Event.Ctx" internal/zerologapi/zerologapi.go \
    's/Keeps: AllSources, Source: SourceContext,/Keeps: AllSources, Source: SourceEvent,/' \
    go test -tags leanmodel -count=1 -run TestLibraryModelAgreesWithLean ./internal/zerologapi
control "Logger.Printf is not direct logging" internal/zerologapi/zerologapi.go \
    's/strings\.HasPrefix\(fn\.Name\(\), "Print"\)/strings.HasPrefix(fn.Name(), "Printl")/' \
    go test -tags leanmodel -count=1 -run TestLibraryModelAgreesWithLean ./internal/zerologapi
control "UpdateContext is no update in place" internal/zerologapi/zerologapi.go \
    's/\t\{TypeLogger, "UpdateContext"\}: \{Kind: KindInPlaceUpdate, Recv: TypeLogger\},\n//' \
    go test -tags leanmodel -count=1 -run TestLibraryModelAgreesWithLean ./internal/zerologapi
control "a method of Event that returns nothing is not a terminator" internal/zerologapi/zerologapi.go \
    's/case void && m\.Recv == TypeEvent:/case void \&\& m.Recv == TypeEvent \&\& fn.Name() != "Send":/' \
    go test -tags leanmodel -count=1 -run TestLibraryModelAgreesWithLean ./internal/zerologapi
control "Context.CreateDict is followed" internal/zerologapi/zerologapi.go \
    's/\{TypeContext, "CreateDict"\}: \{Recv: TypeContext, Result: TypeEvent, Keeps: AllSources\},/{TypeContext, "CreateDict"}: {Kind: KindHandoff, Recv: TypeContext, Result: TypeEvent, Keeps: AllSources},/' \
    go test -tags leanmodel -count=1 -run TestLibraryModelAgreesWithLean ./internal/zerologapi
control "zerolog.Ctx counts as an Event.Ctx" internal/zerologapi/zerologapi.go \
    's/Result: TypeLogger, Source: SourceStored\}/Result: TypeLogger, Source: SourceEvent}/' \
    go test -tags leanmodel -count=1 -run TestLibraryModelAgreesWithLean ./internal/zerologapi
# Every proof still builds with these two bugs in the port, so only the test
# catches them: a citation that is off by one, and a result that is of
# another type than the signature's.
control --lean "the port cites the wrong line" proof/ZerologLintCtx/Zerolog.lean \
    's/ev "Msg" 115 /ev "Msg" 116 /' \
    go test -tags leanmodel -count=1 -run TestLibraryModelAgreesWithLean ./internal/zerologapi
control --lean "the port gives Logger.Level another result" proof/ZerologLintCtx/Zerolog.lean \
    's/lg "Level" "log\.go" 311 \.copiesSlot \.logger/lg "Level" "log.go" 311 .copiesSlot .context/' \
    go test -tags leanmodel -count=1 -run TestLibraryModelAgreesWithLean ./internal/zerologapi
# A gap row that no longer differs is stale: Discard answered as the port
# says, with its row still there.
control "Discard is fixed, and its known gap stays" internal/zerologapi/zerologapi.go \
    's/(\t\{TypeEvent, "CreateDict"\}: \{\n\t\tKind: KindChain, Recv: TypeEvent, Result: TypeEvent, Keeps: AllSources,\n\t\},\n)/$1\t{TypeEvent, "Discard"}: {Kind: KindChain, Recv: TypeEvent, Result: TypeEvent, Keeps: AllSources},\n/' \
    go test -tags leanmodel -count=1 -run TestLibraryModelAgreesWithLean ./internal/zerologapi

# The verify.sh controls build the proofs with their bug. Leave zlcmodel
# built from the real files.
control "a proof skips the kernel's check" proof/ZerologLintCtx/Verdict.lean \
    's/\nnamespace ZerologLintCtx\n/\nset_option debug.skipKernelTC true\n\nnamespace ZerologLintCtx\n/' \
    ./proof/verify.sh
control "a proof is left as sorry" proof/ZerologLintCtx/Verdict.lean \
    's/(theorem swap_swap \(a : Verdict\) : swap \(swap a\) = a := by\n)  cases a <;> rfl/$1  sorry/' \
    ./proof/verify.sh
control "a proof file is not imported" proof/ZerologLintCtx.lean \
    's/import ZerologLintCtx\.Zerolog\n//' \
    ./proof/verify.sh
rebuild_lean

if [ "$failed" -eq 0 ]; then
    echo "all $total controls caught"
fi
exit $failed
