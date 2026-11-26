#!/usr/bin/env bash
# Planted control: controls/WeilBombieriPlant.lean must fail with errors at exactly lines { 10 13 15 17 19 22 24 26 }
# (a set comparison, not a count), none of them a timeout, and nowhere else (the retyped true statements in part B
# must be accepted).
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/WeilBombieriPlant.lean > controls/WeilBombieriPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/WeilBombieriPlant.lean:[0-9]+:[0-9]+: error' controls/WeilBombieriPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="10 13 15 17 19 22 24 26 "
timeouts=$(grep -c 'timeout' controls/WeilBombieriPlant.out)
echo "rc=$rc error-lines={ $got} want={ $want} timeouts=$timeouts"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ] && [ "$timeouts" -eq 0 ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
