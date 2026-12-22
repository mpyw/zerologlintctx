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

# ZLC_CONTROLS_SHARD=k/n runs only the controls whose place in this file is k
# modulo n, counting from 1, so n runs, one per k, run each control once.
# Unset, all run.
shard=${ZLC_CONTROLS_SHARD:-1/1}
if ! [[ $shard =~ ^([1-9][0-9]*)/([1-9][0-9]*)$ ]] || [ "${BASH_REMATCH[1]}" -gt "${BASH_REMATCH[2]}" ]; then
    echo "ZLC_CONTROLS_SHARD is $shard, not k/n with 1 <= k <= n, such as 2/4" >&2
    exit 2
fi
shard_k=${BASH_REMATCH[1]} shard_n=${BASH_REMATCH[2]}
# ZLC_CONTROLS_FILTER, a bash regex, runs only the controls whose name, file,
# bug or command it matches, such as store\.go|Zerolog\.lean.
filter=${ZLC_CONTROLS_FILTER:-}
# ZLC_CONTROLS_JOBS is how many controls on Go files run at once. The default
# is the number of CPUs.
jobs_max=${ZLC_CONTROLS_JOBS:-$(getconf _NPROCESSORS_ONLN 2>/dev/null || echo 2)}
if ! [[ $jobs_max =~ ^[1-9][0-9]*$ ]]; then
    echo "ZLC_CONTROLS_JOBS is $jobs_max, not a positive number" >&2
    exit 2
fi

# Colors on a terminal and in GitHub Actions, unless NO_COLOR is set.
c_green= c_red= c_yellow= c_dim= c_off=
if [ -z "${NO_COLOR:-}" ] && { [ -t 1 ] || [ "${GITHUB_ACTIONS:-}" = true ]; }; then
    c_green=$'\033[32m' c_red=$'\033[1;31m' c_yellow=$'\033[33m' c_dim=$'\033[2m' c_off=$'\033[0m'
fi

# Each control writes its outcome to $work/<place>, then the seconds it took to
# $work/<place>.secs. A line is printed as each finishes, and the outcomes in
# the order of this file once all have.
work=$(mktemp -d)
place=0 ran=0 counting=false finished=0 start=$SECONDS
running=()

# control [--lean] <name> <file> <perl substitution> <command that must fail>
#
# A bug in a Go file is never written to the checkout. The edited copy reaches
# the go command through -overlay, set in GOFLAGS so that the go commands the
# tests start build it too. So controls on Go files run in parallel. Their
# tests write only under t.TempDir() and run zlcmodel without writing it, so
# no two of them share a file.
#
# A bug in any other file is written in place, so it runs alone: the running
# controls finish first, and later ones wait for it.
#
# With --lean, the bug is in the Lean model. zlcmodel is built with it,
# and the bug must still build, so that the command catches it, not lake
# build. Then zlcmodel is built again from the restored file, so that
# later controls run the real model.
#
# A bug in a Go file must still compile, tests included, so that the command
# catches it, not the compiler.
control() {
    place=$((place + 1))
    if [ $(((place - 1) % shard_n + 1)) -ne "$shard_k" ]; then
        return
    fi
    if [ -n "$filter" ] && ! [[ "$*" =~ $filter ]]; then
        return
    fi
    ran=$((ran + 1))
    if $counting; then
        return
    fi
    local lean=false
    if [ "$1" = --lean ]; then
        lean=true
        shift
    fi
    if ! $lean && [[ $2 == *.go ]]; then
        while [ "$(jobs -rp | wc -l)" -ge "$jobs_max" ]; do
            print_finished
            sleep 0.2
        done
        timed overlay_control "$@" &
        running+=("$place")
    else
        if [ ${#running[@]} -gt 0 ]; then
            progress "${c_dim}$(printf "%-12s" waiting)${c_off}" "for $(jobs -rp | wc -l | tr -d " ") running controls, to run $1 alone"
            while [ ${#running[@]} -gt 0 ]; do
                print_finished
                sleep 0.2
            done
        fi
        wait
        running+=("$place")
        timed in_place_control "$lean" "$@"
        print_finished
    fi
}

# timed <function> <args> runs a control, writing its outcome and the seconds
# it took.
timed() {
    local t0=$SECONDS
    "$@" >"$work/$place" 2>&1
    echo $((SECONDS - t0)) >"$work/$place.secs"
}

# print_finished prints a line for each running control that has finished.
print_finished() {
    local p line still=()
    for p in ${running[@]+"${running[@]}"}; do
        if [ ! -f "$work/$p.secs" ]; then
            still+=("$p")
            continue
        fi
        finished=$((finished + 1))
        if [ ! -s "$work/$p" ]; then
            echo "BROKEN control $p: it wrote no outcome" >"$work/$p"
        fi
        while IFS= read -r line; do
            progress "$(colored "${line%% *}")" "${line#* }  ${c_dim}$(cat "$work/$p.secs")s${c_off}"
        done <"$work/$p"
    done
    running=(${still[@]+"${still[@]}"})
}

# progress <kind> <text> prints a line with the count of finished controls and
# the time since the start.
progress() {
    local secs=$((SECONDS - start))
    printf '%s%*d/%d  %d:%02d%s  %-12s  %s\n' "$c_dim" "${#total}" "$finished" "$total" \
        $((secs / 60)) $((secs % 60)) "$c_off" "$1" "$2"
}

colored() {
    case $1 in
    caught) printf '%s%-12s%s' "$c_green" "$1" "$c_off" ;;
    MISSED) printf '%s%-12s%s' "$c_red" "$1" "$c_off" ;;
    *) printf '%s%-12s%s' "$c_yellow" "$1" "$c_off" ;;
    esac
}

# seed <name> <file> <perl substitution> <copy> writes the file with the bug to
# copy. It prints why the control proves nothing when the bug does not apply.
seed() {
    local name="$1" file="$2" subst="$3" copy="$4"
    if [ ! -f "$file" ]; then
        echo "BROKEN $name: no file $file"
        return 1
    fi
    cp "$file" "$copy"
    perl -0pi -e "$subst" "$copy"
    if cmp -s "$file" "$copy"; then
        echo "INCONCLUSIVE $name: the bug no longer applies to $file"
        return 1
    fi
}

# check <name> <log> <command> runs the command that must fail. A test that
# times out also fails, but proves nothing about the bug.
check() {
    local name="$1" log="$2"
    shift 2
    if "$@" >"$log" 2>&1; then
        echo "MISSED $name: the check passed with the bug seeded"
    elif grep -q 'test timed out after' "$log"; then
        echo "INCONCLUSIVE $name: the check timed out, so it proves nothing"
    else
        echo "caught $name"
    fi
}

overlay_control() {
    local name="$1" file="$2" subst="$3"
    shift 3
    local dir copy
    dir=$(mktemp -d "$work/overlay.XXXXXX")
    copy="$dir/$(basename "$file")"
    seed "$name" "$file" "$subst" "$copy" || return
    printf '{"Replace":{"%s":"%s"}}\n' "$PWD/$file" "$copy" >"$dir/overlay.json"
    export GOFLAGS="${GOFLAGS:+$GOFLAGS }-overlay=$dir/overlay.json"
    if ! go test -tags leanmodel -count=1 -run "^\$" "./$(dirname "$file")" >/dev/null 2>&1; then
        echo "BROKEN $name: the bug doesn't compile, so the compiler catches it, not the check"
    else
        check "$name" "$dir/log" "$@"
    fi
}

in_place_control() {
    local lean="$1" name="$2" file="$3" subst="$4"
    shift 4
    local seeded
    seeded=$(mktemp "$work/seeded.XXXXXX")
    seed "$name" "$file" "$subst" "$seeded" || return
    pending_file=$file pending_backup=$(mktemp "$work/backup.XXXXXX")
    cp "$file" "$pending_backup"
    cp "$seeded" "$file"
    if $lean && ! rebuild_lean; then
        echo "BROKEN $name: the Lean model doesn't build with the bug, so lake build catches it, not the check"
    else
        check "$name" "$seeded.log" "$@"
    fi
    restore_pending
    if $lean && ! rebuild_lean; then
        echo "BROKEN $name: the Lean model doesn't build once $file is restored"
    fi
}

rebuild_lean() { (cd proof && lake build zlcmodel >/dev/null 2>&1); }

# restore_pending puts back the file a control edits in place. The trap runs it
# when the script stops, so an interrupted run leaves no bug seeded.
pending_file= pending_backup=
restore_pending() {
    if [ -n "$pending_file" ]; then
        cp "$pending_backup" "$pending_file"
        pending_file= pending_backup=
    fi
}
cleanup() {
    restore_pending
    if [ -n "$work" ] && [ -d "$work" ]; then
        rm -r -- "$work"
    fi
}
trap cleanup EXIT
trap 'kill $(jobs -p) 2>/dev/null; wait; cleanup; exit 130' INT TERM

controls() {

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
    's/if ssaflow\.IsNilConst\(v\) \|\| tr\.givesNil\(v, st\) \{\n\t\treturn neutral/if ssaflow.IsNilConst(v) || tr.givesNil(v, st) {\n\t\treturn no/' \
    go test -tags leanmodel -count=1 -failfast -run TestProgramAgreesWithLean .
# Event.Discard returns nil (#406).
control "a call that returns nil is no nil event on a Phi" internal/chain/tracing.go \
    's/if ssaflow\.IsNilConst\(v\) \|\| tr\.givesNil\(v, st\) \{/if ssaflow.IsNilConst(v) {/' \
    go test -tags leanmodel -count=1 -failfast -run TestDiscardAgreesWithLean .
control "the trace follows the receiver of a call that returns nil" internal/chain/tracing.go \
    's/\tcase m\.Kind == zerologapi\.KindNil:\n\t\t\/\/ Nothing is made from the receiver: the result is nil\n//' \
    go test -tags leanmodel -count=1 -run TestTraceStateAgreesWithLean ./internal/chain
control --lean "the model takes a call that returns nil for no nil event" proof/ZerologLintCtx/Tracer.lean \
    's/\(p\.ops\[x\]\? == some \.nilConst \|\| p\.givesNil x\)/(p.ops[x]? == some .nilConst)/' \
    go test -tags leanmodel -count=1 -failfast -run TestDiscardAgreesWithLean .
# A nil event read directly logs nothing, so it is yes (#406).
control "a nil event that a method is called on is a no" internal/chain/tracing.go \
    's/(IsNilConst\(v\) && st\.typ == zerologapi\.TypeEvent \{\n\t\t\treturn )yes/$1no/' \
    go test -count=1 -run 'TestZerolog/variables' .
control "a call that returns nil, read directly, is a no" internal/chain/tracing.go \
    's/(c\.api\.Kind == zerologapi\.KindNil && st\.typ == zerologapi\.TypeEvent \{\n\t\treturn )yes/$1no/' \
    go test -tags leanmodel -count=1 -failfast -run TestDiscardAgreesWithLean .
control "a Phi merges with some" internal/chain/tracing.go \
    's/return all\(verdictsOf\(ssaflow\.LiveEdgeValues\(val\)/return some(verdictsOf(ssaflow.LiveEdgeValues(val)/' \
    go test -tags leanmodel -count=1 -failfast -run TestProgramAgreesWithLean .
control "a fresh context counts as a context" internal/chain/tracing.go \
    's/return len\(cc\.Args\) > 0 && isFreshContext/return false \&\& isFreshContext/' \
    go test -tags leanmodel -count=1 -failfast -run TestProgramAgreesWithLean .
control "a func literal call is its returned parameter only" internal/chain/tracing.go \
    's/return tr\.traceValue\(traceLiteralArg\(src\.v, call\), src\.st\)/return tr.traceValue(src.v, src.st)/' \
    go test -tags leanmodel -count=1 -failfast -run 'TestProgramAgreesWithLean|TestOrCycleAgreesWithLean' .
# Before #441, a func literal call was its returned value, traced through
# every call, or else this call's argument: a merge with some, which a loop
# closes a cycle through.
control "a func literal call is its returned parameter, or else the argument" internal/chain/tracing.go \
    's/return tr\.traceValue\(traceLiteralArg\(src\.v, call\), src\.st\)/return tr.traceValue(src.v, src.st).or(func() verdict { return tr.traceValue(traceLiteralArg(src.v, call), src.st) })/' \
    go test -count=1 -run TestTraceOrderDoesNotMatter .
control "a func literal's summary takes a call of a func literal for a value" internal/chain/tracing.go \
    's/if !declared \{\n\t\t\treturn tr\.summarizeLiteralCall\(val, 0, st, w\)/if !declared {\n\t\t\treturn false/' \
    go test -count=1 -run 'TestZerolog/^iife$' .
control "a group of func literals is walked once" internal/chain/tracing.go \
    's/if sums\.low != depth \|\| !sums\.grew \{/if true {/' \
    go test -count=1 -run 'TestZerolog/^iife$' .
control "a summary in a group is not walked again on the next pass" internal/chain/tracing.go \
    's/case s\.gen == sums\.gen:/case s.depth < 0:/' \
    go test -count=1 -run 'TestZerolog/^iife$' .
# Before the fix in #462, a summary in a group was found again on each pass
# over the one that read it, which took time exponential in the group's size.
control "a summary in a group is dropped before the group is done" internal/chain/tracing.go \
    's/sums\.open = append\(sums\.open, s\)/delete(sums.done, s.key)/' \
    go test -count=1 -run TestManyFuncLiteralsCallingEachOther .
control "a pointer parameter returned is traced through every call" internal/chain/tracing.go \
    's/sources, ok := tr\.literalResolver\(w, st\)\.Resolve\(val, w\.ret\)\n\t\tif ok \{\n\t\t\ttr\.summarizeResolved\(sources, st, w\)\n\t\t\}\n\t\treturn ok/return false/' \
    go test -count=1 -run 'TestZerolog/^iife$' .

# The exporter does not give the body of a func literal, so a terminator on
# its parameter is held to the fixtures.
control "a func literal parameter has context when one call passes it" internal/chain/tracing.go \
    's/return all\(verdictsOf\(calls, func\(call ssa\.CallInstruction\) verdict \{/return some(verdictsOf(calls, func(call ssa.CallInstruction) verdict {/' \
    go test -count=1 -run 'TestZerolog/^iife$' .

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
    's/return !ok \|\| !w\.positions\.Reaches\(def, def\)/_, _ = def, ok\n\treturn false/' \
    go test -tags leanmodel -count=1 -run 'TestProgramAgreesWithLean/through_memory' .
control "an index that a loop computes again is one value" internal/ssaflow/store.go \
    's/return !ok \|\| !w\.positions\.Reaches\(def, def\)/_, _ = def, ok\n\treturn true/' \
    go test -tags leanmodel -count=1 -run 'TestProgramAgreesWithLean/through_memory' .
# A slice that make returns holds nil events, as a variable does (#411).
control "a read of a slice that no store reaches is a no" internal/ssaflow/store.go \
    's/return r, storeMadeAndKept\(at\.root\) \/\//return r, false \/\//' \
    go test -tags leanmodel -count=1 -run 'TestProgramAgreesWithLean/through_memory' .
# Only a slice that stays in the function: a call may write one passed to it.
control "a slice from make that escapes holds nil events" internal/ssaflow/store.go \
    's/(made, isMade := root\.\(\*ssa\.MakeSlice\)\n)/$1\tif true {\n\t\treturn isMade\n\t}\n/' \
    go test -count=1 -run 'TestZerolog/^memory$' .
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
    go test -tags leanmodel -count=1 -run 'TestProgramAgreesWithLean/^through_closures$' .
control "a closure that is only called reads what reaches where it is made" internal/ssaflow/store.go \
    's/w\.walkBefore\(call, st\)\n/w.walkBefore(mc, st)\n\t\t\t_ = call\n/' \
    go test -tags leanmodel -count=1 -run 'TestProgramAgreesWithLean/^through_closures$' .
control "a closure that is called twice reads what reaches the last call only" internal/ssaflow/store.go \
    's/(\t\tfor _, call := range )calls( \{\n\t\t\tw\.walkBefore\(call, st\))/$1calls[len(calls)-1:]$2/' \
    go test -tags leanmodel -count=1 -run 'TestProgramAgreesWithLean/^through_closures$' .

# A closure that is only deferred: store.go against the deferred closure in
# Prog.lean (Guards.deferAtReturns, deferThrough).
control "a closure that is only deferred reads what reaches the defer" internal/ssaflow/store.go \
    's/w\.walkDeferred\(d, st, false\)/w.walkBefore(d, st)/' \
    go test -tags leanmodel -count=1 -run 'TestProgramAgreesWithLean/^through_deferred_closures$' .
control "the walk back from a return after a defer takes every path" internal/ssaflow/store.go \
    's/through: walkThrough\(d, w\.positions\),/through: nil,/' \
    go test -tags leanmodel -count=1 -run 'TestProgramAgreesWithLean/^through_deferred_closures$' .

# A closure that escapes: store.go against Prog.escOut (Guards.storesAfter,
# loopStops).
control "a closure that escapes reads what reaches where it is made only" internal/ssaflow/store.go \
    's/^\tw\.addStoresAfter\(esc\)$//m' \
    go test -tags leanmodel -count=1 -timeout 20m -run 'TestProgramAgreesWithLean/^through_closures_that_escape$' .
control "the stores after a closure that escapes go on past where its variable is made again" internal/ssaflow/store.go \
    's/(case \*ssa\.Alloc:\n\t\t\tif in == w\.at\.root \{\n\t\t\t\treturn )WalkStop/$1WalkOn/' \
    go test -tags leanmodel -count=1 -timeout 20m -run 'TestProgramAgreesWithLean/^through_closures_that_escape$' .
# A deferred closure that captures a variable declared in a loop: store.go
# against Prog.deferredOut (Guards.loopDefer). The generator makes such a
# closure only where closures escape (loopClosure).
control "a deferred closure reads a variable declared in a loop at the returns" internal/ssaflow/store.go \
    's/deferred && !w\.declaredInLoop\(\) \{/deferred {/' \
    go test -tags leanmodel -count=1 -timeout 20m -run 'TestProgramAgreesWithLean/^through_closures_that_escape$' .
# A nested closure: resolve.go against Prog.topOf (Guards.nestedRuns). The
# walk for it gets back to the entry of the body that calls it, and goes on
# from where that body runs through the variable that body captures.
control "a variable that a nested closure captures is unknown to it" internal/ssaflow/resolve.go \
    's/(\tfor _, mc := range makers \{\n)/$1\t\tif mc.Parent().Parent() != nil {\n\t\t\treturn yield(Resolved{})\n\t\t}\n/' \
    go test -tags leanmodel -count=1 -timeout 20m -run 'TestProgramAgreesWithLean/^through_nested_closures$' .
# A nested closure that is deferred: store.go against Prog.deferOut. The walk
# for it goes back from the returns of the body that deferred it.
control "the walk to the returns after a defer in a closure finds none" internal/ssaflow/store.go \
    's/(\tfn := d\.Parent\(\)\n)/$1\tif fn.Parent() != nil {\n\t\treturn nil\n\t}\n/' \
    go test -tags leanmodel -count=1 -timeout 20m -run 'TestProgramAgreesWithLean/^through_nested_deferred_closures$' .
# A nested closure that escapes: store.go against Prog.lateTop
# (Guards.lateRuns). It may run after the body that made it returns, so the
# walk goes on from each call of that body with the stores after the call too
# (#473).
control "a closure passed on in a body leaves out the stores after a call of the body" internal/ssaflow/store.go \
    's/(\t\t\tif w\.late) \{\n(\t\t\t\tw\.addStoresAfter\(call\))/$1 \&\& false {\n$2/' \
    go test -tags leanmodel -count=1 -timeout 20m -run 'TestProgramAgreesWithLean/^through_nested_closures_that_escape$' .
control "the entry of a body that a closure passed on there walks to is read as for a call" internal/ssaflow/store.go \
    's/(slices\.Clone\(w\.at\.path\)\}), w\.late\)/$1, false)/' \
    go test -tags leanmodel -count=1 -timeout 20m -run 'TestProgramAgreesWithLean/^through_nested_closures_that_escape$' .

# The walk for a Ctx call in place: event.go against InPlace.lean, both ways.
# The test stops at its first failing case, and shrinks it for a second at
# most, and writes no fail file into the checkout.
inplace=(go test -tags leanmodel -count=1 -run TestCtxInPlaceAgreesWithLean -rapid.shrinktime=1s -rapid.nofailfile .)
control "a path that gets to where the event is made needs no Ctx call" internal/chain/event.go \
    's/return ssaflow\.WalkAbort \/\/ src is made on this path/return ssaflow.WalkStop \/\/ src is made on this path/' \
    "${inplace[@]}"
control "a Ctx call given a fresh context in place is passed over" internal/chain/event.go \
    's/return ssaflow\.WalkAbort \/\/ The last Ctx on this path is given a fresh context/return ssaflow.WalkOn \/\/ The last Ctx on this path is given a fresh context/' \
    "${inplace[@]}"
control "a chain that has context keeps it past a fresh Ctx call in place" internal/chain/event.go \
    's/if len\(calls\.at\) == 0 \|\| inChain && !calls\.fresh \{/if len(calls.at) == 0 || inChain {/' \
    "${inplace[@]}"
control "a nil edge of a Phi carries the event" internal/chain/event.go \
    's/ssaflow\.IsNilConst\(edge\) \|\| q\.isOther\(edge, src, fresh\)/!ssaflow.IsNilConst(edge) \&\& q.isOther(edge, src, fresh)/' \
    "${inplace[@]}"
control "an edge of another event carries the event" internal/chain/event.go \
    's/return \(len\(sources\.list\) > 0 && !sources\.has\(src\)\) \|\| q\.hasCtx\(v\) && !q\.freshCallCanRunOn\(src\)/return q.hasCtx(v) \&\& !q.freshCallCanRunOn(src)/' \
    "${inplace[@]}"
control "an edge with context of its own carries the event" internal/chain/event.go \
    's/return \(len\(sources\.list\) > 0 && !sources\.has\(src\)\) \|\| q\.hasCtx\(v\) && !q\.freshCallCanRunOn\(src\)/return len(sources.list) > 0 \&\& !sources.has(src)/' \
    "${inplace[@]}"
control "a Ctx call in place counts for every event it can run on" internal/chain/event.go \
    's/case len\(cc\.sources\.list\) == 1 && !cc\.mayNil:/case true:/' \
    "${inplace[@]}"
# #416, #414 and #423: what the walk asks of each Ctx call and each Phi edge.
control "a Ctx call in place counts on a value that may be nil" internal/chain/event.go \
    's/case len\(cc\.sources\.list\) == 1 && !cc\.mayNil:/case len(cc.sources.list) == 1:/' \
    "${inplace[@]}"
# #447: a nil check on the receiver rules nil out where every path to the
# call passes its arm. The Lean model's own counts with the old rule does not
# build: inPlace_nilCheck_silent decides its program is silent.
control "a nil check on the receiver does not rule nil out" internal/chain/event.go \
    's/nilChecked := mayNil && c\.Embedded == nil && ssaflow\.NonNilAt\(c\.Recv, call\)/nilChecked := false/' \
    "${inplace[@]}"
# The generator puts no Ctx call on the nil arm, and seldom one that a check
# of another value would let count, so the fixtures catch these two.
control "a nil check of another value rules nil out" internal/ssaflow/value.go \
    's/\(cmp\.X != v \|\| !IsNilConst\(cmp\.Y\)\) && \(cmp\.Y != v \|\| !IsNilConst\(cmp\.X\)\)/!IsNilConst(cmp.Y) \&\& !IsNilConst(cmp.X)/' \
    go test -count=1 -run 'TestZerolog/inplace' .
control "a nil check rules nil out on its nil arm too" internal/ssaflow/value.go \
    's/\tcase token\.EQL:\n\t\treturn b == pred\.Succs\[1\]/\tcase token.EQL:\n\t\treturn true/' \
    go test -count=1 -run 'TestZerolog/inplace' .
control --lean "the model reads no nil check" proof/Main.lean \
    's/clo := ← j\.getObjValAs\? Bool "clo", nonNil \}/clo := ← j.getObjValAs? Bool "clo", nonNil := none }/' \
    "${inplace[@]}"
# An origin in a loop, which the generator does not write, so the fixture is
# the check: a nil check rules out nil, not the event of another run.
control "a Ctx call that a nil check lets count may hold another run" internal/chain/event.go \
    's/if cc\.nilChecked && !q\.onCarriedPhi\(cc, carried\) \{/if false {/' \
    go test -count=1 -run 'TestZerolog/inplace' .
# #442: Event.Discard returns nil, and disables the event it runs on, but
# zerolog runs the hooks on a disabled event, with no context. The rule before
# #433 took what Discard returns for that event, so a Ctx call on a Phi of it
# counted. The generator puts no Discard and Ctx call on one event in a row
# often enough, so the fixtures catch it.
control "a Ctx call on what Discard returns counts for the event it ran on" internal/chain/callee.go \
    's/return c\.api\.Recv == zerologapi\.TypeEvent && c\.api\.SameAsRecv/return c.api.Recv == zerologapi.TypeEvent \&\& (c.api.SameAsRecv || c.api.Kind == zerologapi.KindNil)/' \
    go test -count=1 -run 'TestZerolog/(inplace|deferred)' .
control "a Ctx call in place on a Phi counts for each event the receiver can be" internal/chain/event.go \
    's/\tcase q\.byMemory\(cc\):\n\t\treturn q\.within\(cc\)/\tcase true:\n\t\treturn q.within(cc)/' \
    "${inplace[@]}"
control "a Ctx call in place on the Phi the path carries does not count" internal/chain/event.go \
    's/\tcase q\.onCarriedPhi\(cc, carried\):\n\t\treturn true\n//' \
    "${inplace[@]}"
# The generated programs seldom call Ctx on a chain of a Phi, so the fixtures
# catch this one, not TestCtxInPlaceAgreesWithLean.
control "a Ctx call in place on a chain of the Phi the path carries does not count" internal/chain/event.go \
    's/on := eventOrigin\(cc\.recv\.next\[0\], q\.ix\.closures\)/on := cc.recv.next[0]/' \
    go test -count=1 -run 'TestZerolog/inplace' .
# #448: a Ctx call on another Phi with the same root as the Phi the path
# carries runs on the same event. This is the rule before #448. The Lean
# model's own counts with that rule does not build: inPlace_samePhi_silent
# decides its program is silent.
control "a Ctx call in place on another Phi of the same event does not count" internal/chain/event.go \
    's/return root == q\.ix\.rootOf\(onPhi\) &&/return onPhi == nil \&\&/' \
    "${inplace[@]}"
# #448: a Ctx call on the root counts for a Phi that is not its own root only
# where the Phi's block dominates the call. Without that, a call on the root
# run again in a loop counts for the event a deferred Phi still holds
# (badDeferredCtxOnRootRunAgainInLoop). The Lean model has no defer in a loop,
# so the fixtures catch this one.
control "a Ctx call in place on the root counts for a Phi that does not dominate it" internal/chain/event.go \
    's/\(root == phi \|\| phi\.Parent\(\) == cc\.call\.Parent\(\) && phi\.Block\(\)\.Dominates\(cc\.call\.Block\(\)\)\)/true/' \
    go test -count=1 -run 'TestZerolog/inplace' .
control "a fresh Ctx call in place counts only on the event alone" internal/chain/event.go \
    's/\(len\(cc\.sources\.list\) == 1 \|\| carried != nil && !q\.carriedByMemory\(cc, carried\)\)/len(cc.sources.list) == 1/' \
    "${inplace[@]}"
# A receiver read from memory, which the Lean model has none of, so the
# fixtures are the check (#431).
control "a fresh Ctx call keeps to the event alone for a receiver read from memory" internal/chain/event.go \
    's/carried != nil \&\& !q\.carriedByMemory\(cc, carried\)/carried != nil \&\& !q.byMemory(cc)/' \
    go test -count=1 -run 'TestZerolog/(freshctx|deferred)' .
control "a fresh Ctx call does not see a Phi through a read of it" internal/chain/event.go \
    's/if phi, ok := q\.ix\.phiOf\(carried\); ok \{\n\t\tcarried = phi/if phi, ok := q.ix.phiOf(carried); ok \&\& false {\n\t\tcarried = phi/' \
    go test -count=1 -run 'TestZerolog/(freshctx|deferred)' .
# #467: a Ctx call given the context in scope on the same value after a fresh
# one undoes it. This is the rule before #467. The generator draws the shape,
# and the fixtures have the issue's programs. The Lean model's own ctxCallOn
# with that rule does not build: inPlace_undoFresh_silent and
# deferred_undoFresh_silent decide their programs are silent.
control "a Ctx call given ctx on the value of a fresh one after it does not undo it" internal/chain/event.go \
    's/return set != nil && cc\.value == set/return false/' \
    go test -tags leanmodel -count=1 -run 'TestCtxInPlaceAgreesWithLean|TestZerolog/freshctx' -rapid.shrinktime=1s -rapid.nofailfile .
control "the walk to the returns after a defer does not undo a fresh Ctx call" internal/chain/event.go \
    's/\t\t\t\tp\.found = p\.before\n/\t\t\t\t_ = p.before\n/' \
    go test -count=1 -run 'TestZerolog/deferred' .
control "the walk to the returns after a defer undoes a fresh Ctx call after a Ctx call on another value" internal/chain/event.go \
    's/\t\t\t\tp\.found = p\.before\n\t\t\t\}\n\t\t\tp\.undo = nil/\t\t\t\tp.found = p.before\n\t\t\t}/' \
    go test -count=1 -run 'TestZerolog/deferred' .
# The walk back from a defer statement starts with the first Ctx call given
# ctx after it, which undoes a fresh one before it on the same value, as on
# the walk back from a return.
control "the walk back from a defer statement forgets the Ctx call given ctx after it" internal/chain/event.go \
    's/\t\t\t\tp\.first = set\n/\t\t\t\t_ = set\n/' \
    go test -count=1 -run 'TestZerolog/deferred' .
# A Phi made again around a loop holds another event. The model has no loop
# that a theorem is about, and the generator seldom draws the two calls around
# one, so the fixtures catch these.
control "the walk back keeps the value of a Ctx call past where it is made again" internal/chain/event.go \
    's/ok && v == p\.set \{/ok \&\& v == p.set \&\& false {/' \
    go test -count=1 -run 'TestZerolog/freshctx' .
control "the walk to the returns after a defer keeps the value of a fresh Ctx call past where it is made again" internal/chain/event.go \
    's/ok && v == p\.undo \{/ok \&\& v == p.undo \&\& false {/' \
    go test -count=1 -run 'TestZerolog/deferred' .
# #414: the differential test meets it on some seeds only, not on its own
# since the shape of #431 joined the generator, so the fixtures check it too.
control "an edge with context of its own ends a path before a fresh Ctx call" internal/chain/event.go \
    's/ \|\| q\.hasCtx\(v\) && !q\.freshCallCanRunOn\(src\)/ || q.hasCtx(v)/' \
    go test -tags leanmodel -count=1 -run 'TestCtxInPlaceAgreesWithLean|TestZerolog/inplace' -rapid.shrinktime=1s -rapid.nofailfile .
# #446: a fresh Ctx call counts there only when it can run before the
# terminator, or before each return for a deferred one.
control "a fresh Ctx call that cannot run before the terminator counts at an edge with context of its own" internal/chain/event.go \
    's/return q\.logAt == nil \|\| q\.ix\.positions\.Reaches\(instr, q\.logAt\)/return true/' \
    "${inplace[@]}"
control "a deferred terminator counts every fresh Ctx call at each return" internal/chain/event.go \
    's/\tat\.logAt = ret\n/\tat.logAt = nil\n/' \
    go test -count=1 -run 'TestZerolog/deferred' .
control "a Phi edge counts for every Phi the path can lead back to" internal/chain/event.go \
    's/values := q\.phisOf\(carried\)/values := q.carriedBy(carried).current/' \
    "${inplace[@]}"
# A deferred terminator: event.go against Chain.lean (deferredAtReturns_needed).
control "a deferred terminator is checked where it is deferred" internal/chain/event.go \
    's/\t\tif deferred \{\n\t\t\tset = q\.ctxSetAfterDefer/\t\tif deferred \&\& false {\n\t\t\tset = q.ctxSetAfterDefer/' \
    go test -count=1 -run 'TestZerolog/deferred' .
control "a deferred terminator is checked where it is deferred, against Chain.lean" internal/chain/event.go \
    's/\t\tif deferred \{\n\t\t\tset = q\.ctxSetAfterDefer/\t\tif deferred \&\& false {\n\t\t\tset = q.ctxSetAfterDefer/' \
    "${inplace[@]}"
# The generator meets the program of #427 on some seeds only, so its fixture
# is the check.
control "the walk to the returns after a defer drops the receiver" internal/chain/event.go \
    's/q\.ctxCallOn\(instr, src, p\.carried, nil, false\)/q.ctxCallOn(instr, src, nil, nil, false)/' \
    go test -count=1 -run 'TestZerolog/deferred' .
# A defer in a loop, which the generator does not write, so its fixtures are
# the check (eventQuery.carriedOn).
control "the walk to the returns after a defer carries the receiver past its Phi" internal/chain/event.go \
    's/phi\.Block\(\) == b \&\& !holds/false \&\& !holds/' \
    go test -count=1 -run 'TestZerolog/deferred' .
control "the walk to the returns after a defer drops the receiver past a Phi that took it" internal/chain/event.go \
    's/\t\t\tvia = next\n/\t\t\t_ = next\n/' \
    go test -count=1 -run 'TestZerolog/deferred' .
control "the walk to the returns after a defer drops the receiver at a Phi of its event made once" internal/chain/event.go \
    's/ \&\& !q\.sameEventOn\(phi\.Edges\[i\], src\)//' \
    go test -count=1 -run 'TestZerolog/deferred' .
control "the walk to the returns after a defer takes an event made in a loop for the deferred one" internal/chain/event.go \
    's/ \&\& q\.ix\.loopOrigin\(src, q\.fn\) == nil\n/\n/' \
    go test -count=1 -run 'TestZerolog/deferred' .
# Its work, which grows with the cube of the Phis in a loop when each path
# keeps a Phi that no path looks at again (#445).
control "the walk to the returns after a defer keeps a Phi no path looks at" internal/chain/event.go \
    's/if via != nil \&\& !q\.ix\.viaKept\(via\)\[b\] \{/if false {/' \
    go test -count=1 -run 'TestEventQueryWorkIsQuadratic/^deferloop$' ./internal/chain
# An origin in a loop, which the Lean model does not have, so the fixtures
# and the oracle are the checks (#451).
control "an element read at another index in the same iteration is never the latest run" internal/chain/event.go \
    's/return r != nil \&\& !r\.latest \&\& !r\.anyLatest/return r != nil \&\& !r.latest/' \
    go test -count=1 -run 'TestZerolog/inplace' .
control "an element read at another index can be the latest run after the event is made again" internal/chain/event.go \
    's/latest := state\.canBeLatest\(\) \&\& g\.reachesFrom\(st\.after, st\.read, origin\)/latest := state.canBeLatest()/' \
    go test -count=1 -run 'TestZerolog/inplace' .

# The oracle: the analyzer against what the generated programs log when they
# run on zerolog, apart from the Lean model (oracle_test.go).
oracle=(go test -tags oracle -count=1 -failfast -run)
control "a fresh context counts as a context, against the oracle" internal/chain/tracing.go \
    's/return len\(cc\.Args\) > 0 && isFreshContext/return false \&\& isFreshContext/' \
    "${oracle[@]}" 'TestOracle/^plain$' .
control "a Phi drops its first edge, against the oracle" internal/chain/tracing.go \
    's/return all\(verdictsOf\(ssaflow\.LiveEdgeValues\(val\),/return all(verdictsOf(ssaflow.LiveEdgeValues(val)[1:],/' \
    "${oracle[@]}" 'TestOracle/^plain$' .
control "a fresh Ctx call in place is passed over, against the oracle" internal/chain/event.go \
    's/return ssaflow\.WalkAbort \/\/ The last Ctx on this path is given a fresh context/return ssaflow.WalkOn \/\/ The last Ctx on this path is given a fresh context/' \
    "${oracle[@]}" 'TestOracle/^Ctx_in_place$' .
# The mixed shape meets #451 past its first 1000 programs.
control "an element read at another index in the same iteration is never the latest run, against the oracle" internal/chain/event.go \
    's/return r != nil \&\& !r\.latest \&\& !r\.anyLatest/return r != nil \&\& !r.latest/' \
    env ZLC_ORACLE_PROGRAMS=1500 "${oracle[@]}" 'TestOracle/^mixed$' .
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
control "Discard returns its receiver" internal/zerologapi/zerologapi.go \
    's/\t\{TypeEvent, "Discard"\}: \{Kind: KindNil, Recv: TypeEvent, Result: TypeEvent\},\n//' \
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

# guards.sh reads the files as text, so these need not build.
control "a guard has no theorem that it is needed" proof/ZerologLintCtx/Tracer.lean \
    's/\n  lateRuns : Bool\n/\n  lateRuns : Bool\n  lateRunsAgain : Bool\n/' \
    ./proof/guards.sh
control "a false alarm has no run that gets to the terminator" proof/ZerologLintCtx/Guards.lean \
    's/\n\/-- A run gets to the terminator of `nilNeutral_needed`\. -\/\ntheorem nilWorld_defines[^\n]*\n[^\n]*\n//' \
    ./proof/guards.sh
control "a guard has no row in INVARIANTS.md" proof/INVARIANTS.md \
    's/\n\| A deferred closure reads a variable declared in a loop [^\n]*//' \
    ./proof/guards.sh
}

# Count the controls this run takes, so that each line can say how far it is.
counting=true
controls
total=$ran
if [ "$total" -eq 0 ]; then
    echo "no control matches ZLC_CONTROLS_FILTER=$filter in shard $shard" >&2
    exit 2
fi
place=0 ran=0 counting=false
controls
while [ ${#running[@]} -gt 0 ]; do
    print_finished
    sleep 0.2
done
wait
rebuild_lean

echo
echo "== $total controls, in file order (shard $shard)"
missed=0
for ((p = 1; p <= place; p++)); do
    [ -f "$work/$p" ] || continue
    while IFS= read -r line; do
        printf '%s  %s\n' "$(colored "${line%% *}")" "${line#* }"
    done <"$work/$p"
    if grep -qv '^caught ' "$work/$p"; then
        missed=$((missed + 1))
    fi
done
if [ "$missed" -ne 0 ]; then
    echo "$missed of $total controls not caught"
    exit 1
fi
echo "all $total controls caught"
