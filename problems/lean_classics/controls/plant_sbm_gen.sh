#!/usr/bin/env bash
# Planted control: controls/SBMGenPlant.lean must fail with errors at exactly lines { 13 18 23 29 34 40 43 48 53 }
# (the proof terms of near misses 1-9; a set comparison, not a count), and nowhere else (the retyped true
# statements and the independent checks after them must be accepted).
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/SBMGenPlant.lean > controls/SBMGenPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/SBMGenPlant.lean:[0-9]+:[0-9]+: error' controls/SBMGenPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="13 18 23 29 34 40 43 48 53 "
echo "rc=$rc error-lines={ $got} want={ $want}"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
