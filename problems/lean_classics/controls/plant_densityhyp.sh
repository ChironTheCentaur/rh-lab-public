#!/usr/bin/env bash
# Planted control: controls/DensityHypPlant.lean must fail with errors at exactly lines { 10 15 19 23 33 38 46 50 57 60 } (a set
# comparison, not a count), and nowhere else (the retyped true statements after them must be accepted).
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/DensityHypPlant.lean > controls/DensityHypPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/DensityHypPlant.lean:[0-9]+:[0-9]+: error' controls/DensityHypPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="10 15 19 23 33 38 46 50 57 60 "
echo "rc=$rc error-lines={ $got} want={ $want}"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
