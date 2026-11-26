#!/usr/bin/env bash
# Planted control: controls/UnifyBPlant.lean must fail with errors at exactly lines { 10 14 18 22 26 30 33 36 40 44 48 51 55 60 66 69 } (a set
# comparison, not a count), and nowhere else (the retyped true statements after them must be accepted).
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/UnifyBPlant.lean > controls/UnifyBPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/UnifyBPlant.lean:[0-9]+:[0-9]+: error' controls/UnifyBPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="10 14 18 22 26 30 33 36 40 44 48 51 55 60 66 69 "
echo "rc=$rc error-lines={ $got} want={ $want}"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
