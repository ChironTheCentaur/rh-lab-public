#!/usr/bin/env bash
# Planted control: controls/BagchiPlant.lean must fail with errors at exactly lines { 9 15 20 25 29 34 37 43 46 }
# (the proof terms of near misses 1-9; a set comparison, not a count), and nowhere else (the retyped true
# statements and the independent π/σ check after them must be accepted).
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/BagchiPlant.lean > controls/BagchiPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/BagchiPlant.lean:[0-9]+:[0-9]+: error' controls/BagchiPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="9 15 20 25 29 34 37 43 46 "
echo "rc=$rc error-lines={ $got} want={ $want}"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
