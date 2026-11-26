#!/usr/bin/env bash
# Planted control: controls/PrimeGapsBPlant.lean must fail with errors at exactly lines { 9 14 18 27 32 } (a set
# comparison, not a count), and nowhere else (the true statements after them must be accepted).
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/PrimeGapsBPlant.lean > controls/PrimeGapsBPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/PrimeGapsBPlant.lean:[0-9]+:[0-9]+: error' controls/PrimeGapsBPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="9 14 18 27 32 "
echo "rc=$rc error-lines={ $got} want={ $want}"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
