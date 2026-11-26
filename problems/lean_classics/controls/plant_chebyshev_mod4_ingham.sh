#!/usr/bin/env bash
# Planted controls for LeanClassics.ChebyshevMod4Ingham (mod-4 race rung R1b).
# controls/ChebyshevMod4InghamPlant.lean must fail with errors at exactly lines { 7 9 11 13 } (a set comparison,
# not a count) and nowhere else: line 7 drops the GRH(χ₄) hypothesis, line 9 swaps the two directions, line 11
# claims GRHchi4 is trivial, line 13 claims the lead set is finite. Lines 15-27 must be accepted: GRHchi4 is
# formal-conjectures' hGRH verbatim (rfl), and both directions and the FC-shaped statement typecheck.
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/ChebyshevMod4InghamPlant.lean > controls/ChebyshevMod4InghamPlant.out 2>&1
rc=$?
got=$(tr -d '\r' < controls/ChebyshevMod4InghamPlant.out | grep -oE '^controls/ChebyshevMod4InghamPlant.lean:[0-9]+:[0-9]+: error' | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="7 9 11 13 "
echo "lean: rc=$rc error-lines={ $got} want={ $want}"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ]; then echo "RED AS PLANTED"; exit 0; else echo "CONTROL BROKEN"; exit 1; fi
