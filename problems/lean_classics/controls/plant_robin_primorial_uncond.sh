#!/usr/bin/env bash
# Planted control: controls/RobinPrimorialUncondPlant.lean must fail with errors at exactly lines { 6 9 }
# (a set comparison, not a count), and nowhere else (ok1, ok2 must be accepted).
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/RobinPrimorialUncondPlant.lean > controls/RobinPrimorialUncondPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/RobinPrimorialUncondPlant.lean:[0-9]+:[0-9]+: error' controls/RobinPrimorialUncondPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="6 9 "
echo "rc=$rc error-lines={ $got} want={ $want}"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
