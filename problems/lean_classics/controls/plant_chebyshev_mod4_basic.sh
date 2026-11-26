#!/usr/bin/env bash
# Planted controls for LeanClassics.ChebyshevMod4Basic (mod-4 race rung R1a).
# controls/ChebyshevMod4BasicPlant.lean must fail with errors at exactly lines { 6 8 10 12 } (a set comparison,
# not a count) and nowhere else: the true values on lines 14-20 must be accepted, so the definitions
# (primeCountingMod, chebyshevModFourLeadSet, chi4) compute the race they claim to.
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/ChebyshevMod4BasicPlant.lean > controls/ChebyshevMod4BasicPlant.out 2>&1
rc=$?
got=$(tr -d '\r' < controls/ChebyshevMod4BasicPlant.out | grep -oE '^controls/ChebyshevMod4BasicPlant.lean:[0-9]+:[0-9]+: error' | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="6 8 10 12 "
echo "lean: rc=$rc error-lines={ $got} want={ $want}"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ]; then echo "RED AS PLANTED"; exit 0; else echo "CONTROL BROKEN"; exit 1; fi
