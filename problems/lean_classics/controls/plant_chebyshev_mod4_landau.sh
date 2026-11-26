#!/usr/bin/env bash
# Planted controls for LeanClassics.ChebyshevMod4{Real,Landau} (mod-4 race rung R1c, no hypothesis).
# controls/ChebyshevMod4LandauPlant.lean must fail with errors at exactly lines { 8 10 12 14 } (a set comparison,
# not a count) and nowhere else: line 8 claims Re L(1/2, chi4) <= 0, line 10 swaps the race directions, line 12
# claims the Landau bound yields a zero, line 14 claims the lead set is finite. Lines 16-30 must be accepted: the
# unconditional theorems with no hypothesis, including formal-conjectures littlewood_mod_four_sign_changes.
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/ChebyshevMod4LandauPlant.lean > controls/ChebyshevMod4LandauPlant.out 2>&1
rc=$?
got=$(tr -d '\r' < controls/ChebyshevMod4LandauPlant.out | grep -oE '^controls/ChebyshevMod4LandauPlant.lean:[0-9]+:[0-9]+: error' | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="8 10 12 14 "
echo "lean: rc=$rc error-lines={ $got} want={ $want}"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ]; then echo "RED AS PLANTED"; exit 0; else echo "CONTROL BROKEN"; exit 1; fi
