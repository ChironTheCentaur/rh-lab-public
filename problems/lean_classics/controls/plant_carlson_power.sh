#!/usr/bin/env bash
# Planted control: controls/CarlsonPowerPlant.lean must fail with errors at exactly lines { 11 16 21 26 31 35 39 43 47 57 } (a set
# comparison, not a count), and nowhere else (the retyped true statements after them must be accepted).
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/CarlsonPowerPlant.lean > controls/CarlsonPowerPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/CarlsonPowerPlant.lean:[0-9]+:[0-9]+: error' controls/CarlsonPowerPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="11 16 21 26 31 35 39 43 47 57 "
echo "rc=$rc error-lines={ $got} want={ $want}"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
