#!/usr/bin/env bash
# Planted control: controls/LeeYangPlant.lean must fail with errors at exactly lines { 10 13 16 19 22 25 28 31 35 38 } (a set
# comparison, not a count), and nowhere else (the retyped true statements after them must be accepted).
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/LeeYangPlant.lean > controls/LeeYangPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/LeeYangPlant.lean:[0-9]+:[0-9]+: error' controls/LeeYangPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="10 13 16 19 22 25 28 31 35 38 "
echo "rc=$rc error-lines={ $got} want={ $want}"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
