#!/usr/bin/env bash
# R3 planted control: controls/MaximizersPlant.lean must fail with errors at exactly lines { 5 7 9 } (a set comparison,
# not a count), and nowhere else (the true statements on lines 11, 13, 15 must be accepted).
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/MaximizersPlant.lean > controls/MaximizersPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/MaximizersPlant.lean:[0-9]+:[0-9]+: error' controls/MaximizersPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="5 7 9 "
echo "rc=$rc error-lines={ $got} want={ $want}"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
