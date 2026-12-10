#!/usr/bin/env bash
# Prints a #print axioms line for every theorem under ZerologLintCtx/, at any
# depth, so verify.sh can check that Axioms.lean leaves none out. A file may
# hold no theorem. A theorem declared in a form this script can't list (an
# attribute, protected, private, indented) fails the run, so no theorem can
# skip the axiom check. The name of each is its namespace, which may be
# nested, then its own name, so a file may open a namespace inside another.

set -euo pipefail
cd "$(dirname "$0")"

body="theorem [A-Za-z_0-9'.]+"
loose="^[[:space:]]*(@\[[^]]*\][[:space:]]*)?((private|protected|noncomputable|nonrec)[[:space:]]+)*theorem[[:space:]]"

find ZerologLintCtx -name '*.lean' | sort | while read -r f; do
    if grep -nE "$loose" "$f" | grep -vE "^[0-9]+:$body"; then
        echo "theorems.sh: $f declares a theorem in a form this script can't list; write it as 'theorem name' at the start of a line" >&2
        exit 1
    fi
    awk '
        /^namespace [A-Za-z_0-9'"'"'.]+/ { depth++; ns[depth] = $2; next }
        /^end [A-Za-z_0-9'"'"'.]+/ { if (depth > 0 && ns[depth] == $2) depth--; next }
        /^theorem [A-Za-z_0-9'"'"'.]+/ {
            full = ""
            for (i = 1; i <= depth; i++) full = full ns[i] "."
            print "#print axioms " full $2
        }' "$f"
done | sort
