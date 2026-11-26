#!/usr/bin/env bash
# Planted controls for LeanClassics.PsiExplicit and LeanClassics.RampExplicit.
# (1) controls/PsiExplicitPlant.lean must fail with errors at exactly lines { 6 10 13 16 19 22 27 } (a set
#     comparison, not a count) and nowhere else (the retyped true statements after them must be accepted).
# (2) Statement-shape check ("the constant is a named term, no ∃"): the statements of the explicit theorems, from
#     `theorem|lemma NAME` up to the first `:=`, and the bodies of the constant definitions, must contain no `∃`.
#     Planted: the ∃-form originals PsiSharpB.psi_sharp_explicit_b, PsiSharpB.err_bound_b,
#     VonKoch.exists_ramp_bound, VonKoch.gammaBracket_bound and VonKochSharp.carrier_le MUST be flagged, so the
#     check is shown to fail on the shape it exists to refuse. Real and planted name sets are compared as sets.
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/PsiExplicitPlant.lean > controls/PsiExplicitPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/PsiExplicitPlant.lean:[0-9]+:[0-9]+: error' controls/PsiExplicitPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="6 10 13 16 19 22 27 "
echo "lean: rc=$rc error-lines={ $got} want={ $want}"
ok1=0; if [ "$rc" -ne 0 ] && [ "$got" = "$want" ]; then ok1=1; fi
# statement text of NAME in FILE: from its `theorem`/`lemma`/`def` line to the first `:=` (inclusive), CR stripped
stmt() { tr -d '\r' < "$1" | awk -v n="$2" '
  $0 ~ "^(theorem|lemma|def) "n"([ ({:]|$)" {on=1}
  on {print; if (index($0, ":=")) exit}'; }
body() { tr -d '\r' < "$1" | awk -v n="$2" '$0 ~ "^def "n" " {sub(/.*:=/, ""); print; exit}'; }
flag() { if grep -q '∃' ; then echo "$1"; fi; }
P=LeanClassics/PsiExplicit.lean; R=LeanClassics/RampExplicit.lean
real="$P:psi_explicit $P:psi_explicit_liu $P:psi_explicit_oai $P:psi_explicit_rh $P:Cpsi_eq $P:gammaBracket_le
  $P:gamma_term_bound_explicit $P:carrier_le_explicit $P:W_low_le_A₀ $R:ramp_bound_explicit"
plant="LeanClassics/PsiSharpB.lean:psi_sharp_explicit_b LeanClassics/PsiSharpB.lean:err_bound_b
  LeanClassics/VonKoch.lean:exists_ramp_bound LeanClassics/VonKoch.lean:gammaBracket_bound
  LeanClassics/VonKochSharp.lean:carrier_le"
defs="$P:Cpsi $P:Kg $P:Cd $P:K₀e $P:A₀ $R:rampC"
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
