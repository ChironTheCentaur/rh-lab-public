#!/usr/bin/env bash
# Planted control: controls/WeilPlant.lean must fail with errors at exactly lines { 10 13 19 21 24 28 31 34 }
# (a set comparison, not a count), none of them a timeout, and nowhere else (the retyped true statements in part B
# must be accepted).
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/WeilPlant.lean > controls/WeilPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/WeilPlant.lean:[0-9]+:[0-9]+: error' controls/WeilPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="10 13 19 21 24 28 31 34 "
timeouts=$(grep -c 'timeout' controls/WeilPlant.out)
echo "rc=$rc error-lines={ $got} want={ $want} timeouts=$timeouts"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ] && [ "$timeouts" -eq 0 ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
