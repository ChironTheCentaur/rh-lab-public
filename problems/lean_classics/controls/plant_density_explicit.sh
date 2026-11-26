#!/usr/bin/env bash
# Planted control: controls/DensityExplicitPlant.lean must fail with errors at exactly lines { 9 13 17 21 24 27 32 37 40 45 } (a set
# comparison, not a count), and nowhere else (the retyped true statements after them must be accepted).
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/DensityExplicitPlant.lean > controls/DensityExplicitPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/DensityExplicitPlant.lean:[0-9]+:[0-9]+: error' controls/DensityExplicitPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="9 13 17 21 24 27 32 37 40 45 "
echo "rc=$rc error-lines={ $got} want={ $want}"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
