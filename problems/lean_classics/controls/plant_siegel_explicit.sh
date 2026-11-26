#!/usr/bin/env bash
# Planted controls for LeanClassics.SiegelExplicit.
# (1) controls/SiegelExplicitPlant.lean must fail with errors at exactly lines { 6 8 10 12 14 } (a set comparison,
#     not a count) and nowhere else (the retyped true statements after them must be accepted).
# (2) Statement-shape check (an outside check for "constant is a named term"): the statements of the
#     explicit theorems, from `theorem NAME` up to the first `:=`, and the bodies of the constant definitions, must
#     contain no `∃`. Planted: the ∃-form theorems exists_absolute_real_zero_gap_of_{liu,oai} MUST be flagged, so the
#     check is shown to fail on the shape it exists to refuse. Real and planted name sets are compared as sets.
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
src=LeanClassics/SiegelExplicit.lean
lake env lean controls/SiegelExplicitPlant.lean > controls/SiegelExplicitPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/SiegelExplicitPlant.lean:[0-9]+:[0-9]+: error' controls/SiegelExplicitPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="6 8 10 12 14 "
echo "lean: rc=$rc error-lines={ $got} want={ $want}"
ok1=0; if [ "$rc" -ne 0 ] && [ "$got" = "$want" ]; then ok1=1; fi
# statement text of NAME: from its `theorem`/`def` line to the first `:=` (inclusive line), CR stripped
stmt() { tr -d '\r' < "$src" | awk -v n="$1" '
  $0 ~ "^(theorem|lemma|def) "n"([ ({:]|$)" {on=1}
  on {print; if (index($0, ":=")) exit}'; }
body() { tr -d '\r' < "$src" | awk -v n="$1" '$0 ~ "^def "n" " {sub(/.*:=/, ""); print; exit}'; }
flag() { if grep -q '∃' ; then echo "$1"; fi; }
real="real_zero_gap_of_liu real_zero_gap_of_oai real_zero_gap_of_halfPlane real_zero_le_of_halfPlane thirteen_hundredths_lt_cLiu"
plant="exists_absolute_real_zero_gap_of_liu exists_absolute_real_zero_gap_of_oai"
flagged=""; empty=""
for n in $real $plant; do
  s=$(stmt "$n"); [ -n "$s" ] || empty="$empty $n"
  f=$(printf '%s\n' "$s" | flag "$n"); flagged="$flagged $f"
done
for d in bLiuD cOAI cLiu; do
  b=$(body "$d"); [ -n "$b" ] || empty="$empty $d"
  f=$(printf '%s\n' "$b" | flag "$d"); flagged="$flagged $f"
done
norm() { printf '%s\n' $1 | grep . | LC_ALL=C sort | tr '\n' ' '; }
gotf=$(norm "$flagged"); wantf=$(norm "$plant")
echo "shape: flagged={ $gotf} want={ $wantf} unreadable={$empty }"
ok2=0; if [ -z "$empty" ] && [ "$gotf" = "$wantf" ]; then ok2=1; fi
if [ $ok1 = 1 ] && [ $ok2 = 1 ]; then echo "RED AS PLANTED"; exit 0; else echo "CONTROL BROKEN"; exit 1; fi
