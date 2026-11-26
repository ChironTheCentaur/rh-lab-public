#!/usr/bin/env bash
# Planted controls for LeanClassics.SiegelWalfiszB on every zero-free half-plane).
# controls/SiegelWalfiszBPlant.lean must fail with errors at exactly lines { 6 8 10 12 14 } (a set comparison,
# not a count) and nowhere else: the retyped true statements after them (lines 16-19) must be accepted.
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/SiegelWalfiszBPlant.lean > controls/SiegelWalfiszBPlant.out 2>&1
rc=$?
got=$(tr -d '\r' < controls/SiegelWalfiszBPlant.out | grep -oE '^controls/SiegelWalfiszBPlant.lean:[0-9]+:[0-9]+: error' | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="6 8 10 12 14 "
echo "lean: rc=$rc error-lines={ $got} want={ $want}"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ]; then echo "RED AS PLANTED"; exit 0; else echo "CONTROL BROKEN"; exit 1; fi
