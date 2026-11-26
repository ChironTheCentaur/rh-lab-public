#!/bin/bash
# Planted controls for the kernel girth checker (GraphClassics/CageCheck.lean). Run from anywhere; needs the
# graph_classics Lean project built (lake build GraphClassics.CubicCageGraphs).
# Each RED case claims something false and MUST fail to elaborate with a `decide` error; the GREEN case is the
# same harness with a true claim and MUST compile with no error (so a RED failure is not a harness failure).
# Prints one verdict per case and CONTROLS PASS iff every case behaved as required.
LEAN=$(cd "$(dirname "$0")/../../graph_classics/lean" && pwd)
T=$(mktemp -d); ok=1
run() { # name expect(red|green) body
  printf 'import GraphClassics.CubicCageGraphs\nopen GraphClassics.CageCheck GraphClassics.CubicCages\n%s\n' "$3" > "$T/$1.lean"
  out=$(cd "$LEAN" && lake env lean "$T/$1.lean" 2>&1)
  if [ "$2" = red ]; then
    if grep -q "error" <<<"$out" && grep -qi "decide" <<<"$out"; then echo "RED-CAUGHT  $1"; else echo "RED-MISSED  $1"; ok=0; fi
  else
    if grep -q "error" <<<"$out"; then echo "GREEN-BROKEN $1: $out"; ok=0; else echo "GREEN-OK    $1"; fi
  fi
}
run green_tutte8_8 green 'example : ((8 : ℕ) : ℕ∞) ≤ tutte8.egirth := le_egirth_of_noShortB (m := 5) (by decide)'
run red_tutte8_9 red 'example : ((9 : ℕ) : ℕ∞) ≤ tutte8.egirth := le_egirth_of_noShortB (m := 6) (by decide)'
run red_mcgee_8 red 'example : ((8 : ℕ) : ℕ∞) ≤ mcgee.egirth := le_egirth_of_noShortB (m := 5) (by decide)'
run red_petersen_6 red 'example : ((6 : ℕ) : ℕ∞) ≤ petersen.egirth := le_egirth_of_noShortB (m := 3) (by decide)'
# corrupted Tutte-Coxeter table: edges 0-1 and 2-3 rewired to 0-2 and 1-3 (still cubic; creates a short cycle)
python3 - "$LEAN/GraphClassics/CubicCageGraphs.lean" > "$T/bad.txt" <<'PY'
import sys, re
s = open(sys.argv[1]).read()
rows = eval(re.search(r"def tutte8Table : List \(List ℕ\) := (\[\[.*?\]\])\n", s).group(1))
def sw(r, a, b): rows[r] = sorted(b if x == a else x for x in rows[r])
assert 1 in rows[0] and 3 in rows[2] and 2 not in rows[0] and 3 not in rows[1]
sw(0, 1, 2); sw(1, 0, 3); sw(2, 3, 0); sw(3, 2, 1)
print(rows)
PY
BAD=$(cat "$T/bad.txt")
run red_tutte8_rewired red "def badT : List (List ℕ) := $BAD
example : ((8 : ℕ) : ℕ∞) ≤ (tableGraph badT 30).egirth := le_egirth_of_noShortB (m := 5) (by decide)"
run green_rewired_still_cubic green "def badT : List (List ℕ) := $BAD
example : (tableGraph badT 30).IsRegularOfDegree 3 := by unfold SimpleGraph.IsRegularOfDegree; decide"
# regularity check: drop one neighbour of vertex 0 (and the reverse entry)
run red_petersen_degree red 'def badP : List (List ℕ) := [[7, 8], [5, 6, 9], [4, 6, 8], [4, 5, 7], [2, 3, 9], [1, 3, 8], [1, 2, 7], [0, 3, 6], [0, 2, 5], [1, 4]]
example : (tableGraph badP 10).IsRegularOfDegree 3 := by unfold SimpleGraph.IsRegularOfDegree; decide'
rm -rf "$T"
[ $ok = 1 ] && echo "CONTROLS PASS" || echo "CONTROLS FAIL"
