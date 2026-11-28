#!/usr/bin/env bash
# Planted controls for LeanClassics.{ZeroSumMeanSquare,ChebyshevMod4MeanSquare} (mod-4 race rung R2, hypothesis GRHchi4).
# controls/ChebyshevMod4MeanSquarePlant.lean must fail with errors at exactly lines { 8 10 12 14 } (a set comparison,
# not a count) and nowhere else: line 8 drops the GRH(chi4) hypothesis, line 10 sharpens K X^2 to K X, line 12 claims a
# negative window constant, line 14 drops delta <= 1. Lines 16-30 must be accepted: the three R2 statements under
# GRHchi4, the definition of psi(x, chi4), and GRHchi4 unfolded to formal-conjectures' hGRH.
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/ChebyshevMod4MeanSquarePlant.lean > controls/ChebyshevMod4MeanSquarePlant.out 2>&1
rc=$?
got=$(tr -d '\r' < controls/ChebyshevMod4MeanSquarePlant.out | grep -oE '^controls/ChebyshevMod4MeanSquarePlant.lean:[0-9]+:[0-9]+: error' | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="8 10 12 14 "
echo "lean: rc=$rc error-lines={ $got} want={ $want}"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ]; then echo "RED AS PLANTED"; exit 0; else echo "CONTROL BROKEN"; exit 1; fi
