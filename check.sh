#!/bin/sh
set -eu
cd "$(dirname "$0")"
export LC_ALL=C
work=.proof-check-$$
mkdir "$work"
export LEAN_PATH="$PWD/$work"
trap 'rm -f "$work"/Mutant.lean "$work"/output "$work"/Midpoints.olean "$work"/Obstruction.olean; rmdir "$work"' 0
trap 'exit 1' HUP INT TERM
run() {
    lean "$@"
}
build() {
    case "$1" in
        lean/Midpoints.lean|lean/Obstruction.lean)
            module=${1#lean/}
            run -j1 -R lean -o "$work/${module%.lean}.olean" "$1" ;;
        *) run -j1 "$1" ;;
    esac
}
run --version | grep 'version 4\.19\.0[ ,)]'
for f in lean/*.lean; do
    if grep -nE '(^|[^a-zA-Z0-9_])(sorry|admit|axiom|unsafe|implemented_by|native_decide|notation|extern|opaque|sorryAx)([^a-zA-Z0-9_]|$)' "$f"; then
        echo "Disallowed declaration or proof in $f" >&2
        exit 1
    fi
    if ! build "$f" > "$work/output"; then
        cat "$work/output"
        exit 1
    fi
    cat "$work/output"
    # Every printed dependency list must consist entirely of standard axioms.
    awk '
        NR==FNR { if ($1=="#print" && $2=="axioms") expected[$3]=1; next }
        {
            name=$1; gsub(/\047/,"",name)
            if (!(name in expected)) exit 1
            delete expected[name]
            if (/^\047[^\047]+\047 does not depend on any axioms$/) next
            if (!/^\047[^\047]+\047 depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$/) exit 1
        }
        END { for (name in expected) exit 1; if (FNR==0) exit 1 }
    ' "$f" "$work/output"
    grep -q '^#print axioms ' "$f"
done
mutate() {
    src=lean/$1.lean
    sed "$2" "$src" > "$work/Mutant.lean"
    if cmp -s "$src" "$work/Mutant.lean"; then exit 1; fi
    if run -j1 "$work/Mutant.lean" > "$work/output" 2>&1; then
        echo "Accepted mutation $2" >&2
        exit 1
    fi
    if ! grep -Eq 'Mutant\.lean:[0-9]+:[0-9]+: error: (type mismatch|tactic |unsolved goals|omega |application type mismatch|expected type)' "$work/output"; then
        cat "$work/output" >&2
        exit 1
    fi
    echo "Rejected mutation $2"
}
mutate Family '/^theorem sharp_lower /s/A < 10\*B/A < 11*B/'
mutate Family '/^theorem every_precision /,/^  obtain /s/10\*q\*q-160\*k\*q-26\*q+52\*k/10*q*q-160*k*q-26*q+52*k+1/'
mutate Upper '/^theorem strict /,/^  obtain /s/q\*E < (10\*q-t)\*P/q*E < (9*q-t)*P/'
