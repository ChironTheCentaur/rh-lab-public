#!/bin/bash
# Every level of this result, end to end, into OUT (default /home/user/work/cages_final):
#   CEGAR / enumeration (cagesat.py) -> certify.sh (validate, LRAT + lrat_check.py, DRAT + drat-trim)
# Levels: no cubic girth>=7 graph on 22 vertices; none of girth>=9 on 46; none of girth>=10 on 62;
# uniqueness at 10/5, 14/6, 24/7, 30/8. Prints one CERTIFIED / NOT CERTIFIED line per level and
# ALL CERTIFIED iff every level is.
set -u
HERE=$(cd "$(dirname "$0")" && pwd); OUT=${1:-/home/user/work/cages_final}; ok=1
lvl() { # dir mode n g [name]
  mkdir -p "$OUT/$1"; python3 "$HERE/cagesat.py" $2 $3 $4 "$OUT/$1" > "$OUT/$1/search.out" 2>&1
  "$HERE/certify.sh" $3 $4 "$OUT/$1" ${5:-} > "$OUT/$1/certify.out" 2>&1
  v=$(python3 -c "import json;print(json.load(open('$OUT/$1/cert.json'))['verdict'])" 2>/dev/null || echo "NOT CERTIFIED")
  echo "$1: $v  $(cat "$OUT/$1/search.out")"; [ "$v" = CERTIFIED ] || ok=0
}
lvl none_n22_g7 cegar 22 7
lvl unique_n10_g5 enum 10 5 petersen
lvl unique_n14_g6 enum 14 6 heawood
lvl unique_n24_g7 enum 24 7 mcgee
lvl unique_n30_g8 enum 30 8 tutte8
lvl none_n46_g9 cegar 46 9
lvl none_n48_g9 cegar 48 9
[ "${SKIP62:-0}" = 1 ] || lvl none_n62_g10 cegar 62 10   # ~68 min search + ~4 h proofs
[ $ok = 1 ] && echo "ALL CERTIFIED" || echo "NOT ALL CERTIFIED"
