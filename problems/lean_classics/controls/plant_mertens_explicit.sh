#!/usr/bin/env bash
# Planted controls for LeanClassics.MertensExplicitG / MertensExplicitSmooth / MertensExplicit (explicit M(x), rungs 3-5).
# (1) controls/MertensExplicitPlant.lean must fail with errors at exactly lines { 11 15 20 22 26 29 34 38 43 47 } (a
#     set comparison, not a count), none by timeout, and nowhere else (the retyped true statements after them must
#     be accepted).
# (2) Statement-shape check ("the constant is a named term, no ∃"): the statements of the new theorems, from
#     `theorem|lemma NAME` up to the first `:=`, and the bodies of the constant definitions, must contain no `∃`.
#     Planted: the ∃-form originals MertensB.G_bound_b, MertensB.smoothed_bound_b, MertensRH.unsmooth MUST be flagged.
# (3) scripts/mertens_explicit_size.py --selftest (interval size of Cmertens; direct-evaluation and planted checks).
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/MertensExplicitPlant.lean > controls/MertensExplicitPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/MertensExplicitPlant.lean:[0-9]+:[0-9]+: error' controls/MertensExplicitPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="11 15 20 22 26 29 34 38 43 47 "
tmo=$(grep -ciE 'heartbeat|timeout' controls/MertensExplicitPlant.out)
echo "lean: rc=$rc error-lines={ $got} want={ $want} timeouts=$tmo"
ok1=0; if [ "$rc" -ne 0 ] && [ "$got" = "$want" ] && [ "$tmo" = 0 ]; then ok1=1; fi
stmt() { tr -d '\r' < "$1" | awk -v n="$2" '
  $0 ~ "^(theorem|lemma|def) "n"([ ({:]|$)" {on=1}
  on {print; if (index($0, ":=")) exit}'; }
body() { tr -d '\r' < "$1" | awk -v n="$2" '
  $0 ~ "^def "n"([ ({:]|$)" {on=1; if (index($0, ":=")) {sub(/.*:=/, ""); print}; next}
  on && /^$/ {exit}
  on {print}'; }
flag() { if grep -q '∃' ; then echo "$1"; fi; }
G=LeanClassics/MertensExplicitG.lean; S=LeanClassics/MertensExplicitSmooth.lean; M=LeanClassics/MertensExplicit.lean
real="$G:G_low $G:inv_zeta1_low $G:norm_zeta1_le_box $G:young_aux $G:inv_zeta_high $G:G_bound_explicit
  $S:mellin_nu_le $S:mellin_nu_deriv_le $S:mellin_smooth_le $S:integral_one_add_abs_rpow $S:phi_bound_explicit
  $S:smoothed_bound_explicit $M:I0_ge $M:nuB_le $M:deriv_nuB_le $M:nuB_mass $M:unsmooth_explicit
  $M:mertens_explicit $M:mertens_explicit_all $M:mertens_explicit_oai $M:mertens_explicit_liu $M:mertens_explicit_rh"
plant="LeanClassics/MertensB.lean:G_bound_b LeanClassics/MertensB.lean:smoothed_bound_b LeanClassics/MertensRH.lean:unsmooth"
defs="$G:L45 $G:Pyoung $G:CG $S:Kphi $M:nu0 $M:I0 $M:nuB $M:Cmertens"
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
python3 scripts/mertens_explicit_size.py --selftest > controls/mertens_explicit_size.out 2>&1
st=$?; tail -1 controls/mertens_explicit_size.out; echo "size selftest rc=$st"
ok3=0; if [ "$st" = 0 ] && tail -1 controls/mertens_explicit_size.out | grep -qx 'SELFTEST PASS'; then ok3=1; fi
if [ $ok1 = 1 ] && [ $ok2 = 1 ] && [ $ok3 = 1 ]; then echo "RED AS PLANTED"; exit 0; else echo "CONTROL BROKEN"; exit 1; fi
