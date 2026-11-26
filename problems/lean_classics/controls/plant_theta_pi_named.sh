#!/usr/bin/env bash
# Planted controls for LeanClassics.ThetaPiNamed (named θ, π − Li and prime-gap constants from Cpsi2).
# (1) controls/ThetaPiNamedPlant.lean must fail with errors at exactly lines { 6 10 14 16 21 26 28 32 36 39 } (a set
#     comparison, not a count) and nowhere else (the retyped true statements after them must be accepted).
# (2) Statement-shape check ("the constant is a named term"): the statements of the explicit theorems, from
#     `theorem|lemma NAME` up to the first `:=`, and the bodies of the constant definitions, must contain no
#     existential constant (`∃ C`, `∃ K`, `∃ A`, `∃ X`, `∃ T`; the prime `∃ p` of the gap statements is the claim).
#     Planted: the ∃-form originals ThetaPiSharpB.theta_sharp_global_b, ThetaPiSharpB.primeCounting_sharp_explicit_b
#     and PrimeGapsB.exists_prime_between_of_zeroFreeRight MUST be flagged.
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/ThetaPiNamedPlant.lean > controls/ThetaPiNamedPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/ThetaPiNamedPlant.lean:[0-9]+:[0-9]+: error' controls/ThetaPiNamedPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="6 10 14 16 21 26 28 32 36 39 "
echo "lean: rc=$rc error-lines={ $got} want={ $want}"
ok1=0; if [ "$rc" -ne 0 ] && [ "$got" = "$want" ]; then ok1=1; fi
stmt() { tr -d '\r' < "$1" | awk -v n="$2" '
  $0 ~ "^(theorem|lemma|def) "n"([ ({:]|$)" {on=1}
  on {print; if (index($0, ":=")) exit}'; }
body() { tr -d '\r' < "$1" | awk -v n="$2" '$0 ~ "^def "n" " {sub(/.*:=/, ""); print; exit}'; }
flag() { if grep -qE '∃ *\(?(C|K|A|X|T)' ; then echo "$1"; fi; }
P=LeanClassics/ThetaPiNamed.lean
real="$P:theta_le_of $P:theta_explicit_sharp $P:theta_explicit $P:primeCounting_le_of $P:primeCounting_explicit_sharp
  $P:primeCounting_explicit_sharp_half $P:prime_gap_of $P:prime_gap_explicit_sharp $P:theta_explicit_sharp_oai
  $P:theta_explicit_sharp_liu $P:primeCounting_explicit_sharp_oai $P:primeCounting_explicit_sharp_liu
  $P:primeCounting_explicit_sharp_rh $P:prime_gap_explicit_sharp_oai $P:prime_gap_explicit_sharp_liu $P:small_at
  $P:Ctheta_eq $P:Kpi78_eq $P:Kpi_eq $P:Cgap_eq"
plant="LeanClassics/ThetaPiSharpB.lean:theta_sharp_global_b LeanClassics/ThetaPiSharpB.lean:primeCounting_sharp_explicit_b
  LeanClassics/PrimeGapsB.lean:exists_prime_between_of_zeroFreeRight"
defs="$P:Ctheta $P:Ctheta1 $P:Kpi78 $P:Kpi $P:Cgap $P:X0gap"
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
