#!/usr/bin/env bash
# Planted controls for LeanClassics.PsiSharpConst.
# (1) controls/PsiSharpConstPlant.lean must fail with errors at exactly lines { 6 10 13 17 22 27 31 } (a set
#     comparison, not a count) and nowhere else (the retyped true statements after them must be accepted).
# (2) Statement-shape check ("the constant is a named term, no ∃"): the statements of the explicit theorems, from
#     `theorem|lemma NAME` up to the first `:=`, and the bodies of the constant definitions, must contain no `∃`.
#     Planted: the ∃-form originals PsiSharpB.psi_sharp_explicit_b and VonKochSharp.carrier_le MUST be flagged.
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/PsiSharpConstPlant.lean > controls/PsiSharpConstPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/PsiSharpConstPlant.lean:[0-9]+:[0-9]+: error' controls/PsiSharpConstPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="6 10 13 17 22 27 31 "
echo "lean: rc=$rc error-lines={ $got} want={ $want}"
ok1=0; if [ "$rc" -ne 0 ] && [ "$got" = "$want" ]; then ok1=1; fi
stmt() { tr -d '\r' < "$1" | awk -v n="$2" '
  $0 ~ "^(theorem|lemma|def) "n"([ ({:]|$)" {on=1}
  on {print; if (index($0, ":=")) exit}'; }
body() { tr -d '\r' < "$1" | awk -v n="$2" '$0 ~ "^def "n" " {sub(/.*:=/, ""); print; exit}'; }
flag() { if grep -q '∃' ; then echo "$1"; fi; }
P=LeanClassics/PsiSharpConst.lean
real="$P:psi_explicit_sharp $P:psi_explicit_sharp_liu $P:psi_explicit_sharp_oai $P:psi_explicit_sharp_rh $P:Cpsi2_eq
  $P:carrier_le_sharp $P:tsum_upper_le_sharp $P:sum_dyadic_le $P:count_window $P:NoLowZeros"
plant="LeanClassics/PsiSharpB.lean:psi_sharp_explicit_b LeanClassics/VonKochSharp.lean:carrier_le"
defs="$P:Cpsi2 $P:K₀s $P:Tj"
flagged=""; empty=""
for fn in $real $plant; do
  f=${fn%%:*}; n=${fn#*:}
  s=$(stmt "$f" "$n"); [ -n "$s" ] || empty="$empty $n"
  g=$(printf '%s\n' "$s" | flag "$n"); flagged="$flagged $g"
done
for fn in $defs; do
  f=${fn%%:*}; n=${fn#*:}
  b=$(body "$f" "$n"); [ -n "$b" ] || empty="$empty $n"
  g=$(printf '%s\n' "$b" | flag "$n"); flagged="$flagged $g"
done
norm() { printf '%s\n' $1 | grep . | LC_ALL=C sort | tr '\n' ' '; }
pn=""; for fn in $plant; do pn="$pn ${fn#*:}"; done
gotf=$(norm "$flagged"); wantf=$(norm "$pn")
echo "shape: flagged={ $gotf} want={ $wantf} unreadable={$empty }"
ok2=0; if [ -z "$empty" ] && [ "$gotf" = "$wantf" ]; then ok2=1; fi
if [ $ok1 = 1 ] && [ $ok2 = 1 ]; then echo "RED AS PLANTED"; exit 0; else echo "CONTROL BROKEN"; exit 1; fi
