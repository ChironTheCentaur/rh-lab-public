#!/usr/bin/env bash
# Planted controls for LeanClassics.ChebyshevMod4Weighted (weighted-bias rung W1).
# controls/ChebyshevMod4WeightedPlant.lean must fail with errors at exactly lines { 6 8 10 12 } (a set comparison,
# not a count) and nowhere else: the true values on lines 14-20 must be accepted, so the definitions
# (s, t, W, BoundedInDensity) compute what they claim, and the main theorem cannot be fed a constant for E.
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/ChebyshevMod4WeightedPlant.lean > controls/ChebyshevMod4WeightedPlant.out 2>&1
rc=$?
got=$(tr -d '\r' < controls/ChebyshevMod4WeightedPlant.out | grep -oE '^controls/ChebyshevMod4WeightedPlant.lean:[0-9]+:[0-9]+: error' | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="6 8 10 12 "
echo "lean: rc=$rc error-lines={ $got} want={ $want}"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ]; then echo "RED AS PLANTED"; exit 0; else echo "CONTROL BROKEN"; exit 1; fi
