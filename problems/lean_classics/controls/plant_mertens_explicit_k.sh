#!/usr/bin/env bash
# Planted controls for LeanClassics.MertensExplicitK (explicit M(x), rungs 1-2).
# (1) controls/MertensExplicitKPlant.lean must fail with errors at exactly lines { 7 10 12 15 21 27 33 } (a set
#     comparison, not a count) and nowhere else (the retyped true statements after them must be accepted).
# (2) Statement-shape check ("the constant is a named term, no ∃"): the statements of the explicit theorems, from
#     `theorem|lemma NAME` up to the first `:=`, must contain no `∃`.
#     Planted: the ∃-form original RHLindelof.norm_zeta_le_lin MUST be flagged.
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/MertensExplicitKPlant.lean > controls/MertensExplicitKPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/MertensExplicitKPlant.lean:[0-9]+:[0-9]+: error' controls/MertensExplicitKPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="7 10 12 15 21 27 33 "
echo "lean: rc=$rc error-lines={ $got} want={ $want}"
ok1=0; if [ "$rc" -ne 0 ] && [ "$got" = "$want" ]; then ok1=1; fi
stmt() { tr -d '\r' < "$1" | awk -v n="$2" '
  $0 ~ "^(theorem|lemma|def) "n"([ ({:]|$)" {on=1}
  on {print; if (index($0, ":=")) exit}'; }
flag() { if grep -q '∃' ; then echo "$1"; fi; }
P=LeanClassics/MertensExplicitK.lean
real="$P:norm_zeta_le_strip $P:norm_zeta_le_five $P:norm_zeta_le_lin_five $P:zeta_five_quarters_eq
  $P:Z_five_quarters_le $P:M1_le $P:inv_bound_explicit"
plant="LeanClassics/RHLindelof.lean:norm_zeta_le_lin"
flagged=""; empty=""
for fn in $real $plant; do
  f=${fn%%:*}; n=${fn#*:}
  s=$(stmt "$f" "$n"); [ -n "$s" ] || empty="$empty $n"
  g=$(printf '%s\n' "$s" | flag "$n"); flagged="$flagged $g"
done
norm() { printf '%s\n' $1 | grep . | LC_ALL=C sort | tr '\n' ' '; }
pn=""; for fn in $plant; do pn="$pn ${fn#*:}"; done
gotf=$(norm "$flagged"); wantf=$(norm "$pn")
echo "shape: flagged={ $gotf} want={ $wantf} unreadable={$empty }"
ok2=0; if [ -z "$empty" ] && [ "$gotf" = "$wantf" ]; then ok2=1; fi
if [ $ok1 = 1 ] && [ $ok2 = 1 ]; then echo "RED AS PLANTED"; exit 0; else echo "CONTROL BROKEN"; exit 1; fi
