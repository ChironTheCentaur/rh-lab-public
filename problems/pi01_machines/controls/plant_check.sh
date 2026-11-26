#!/usr/bin/env bash
# Statement control, run from the package root: `bash controls/plant_check.sh [FILE]`.
# Exit 0 iff the set of lines with an error in FILE equals the set of lines marked `-- FAIL`
# (both sets printed). An empty FAIL set or an empty error set fails.
set -u
f=${1:-controls/Pi01Plant.lean}
want=$(grep -n -- '-- FAIL' "$f" | cut -d: -f1 | sort -n | tr '\n' ' ')
out=$(lake env lean "$f" 2>&1); rc=$?
got=$(printf '%s\n' "$out" | grep -oE "^$f:[0-9]+:[0-9]+: error" | cut -d: -f2 | sort -nu | tr '\n' ' ')
echo "lean_rc=$rc"; echo "want_fail_lines: $want"; echo "error_lines:     $got"
[ -n "$want" ] && [ "$want" = "$got" ] && [ "$rc" -ne 0 ] && { echo "PLANT OK"; exit 0; }
printf '%s\n' "$out" | head -60; echo "PLANT MISMATCH"; exit 1
