#!/usr/bin/env bash
# Planted control: controls/NymanPlant.lean must fail with errors at exactly lines { 11 18 24 28 33 38 46 54 } (a set
# comparison, not a count), and nowhere else (the retyped true statements after them must be accepted).
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/NymanPlant.lean > controls/NymanPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/NymanPlant.lean:[0-9]+:[0-9]+: error' controls/NymanPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="11 18 24 28 33 38 46 54 "
echo "rc=$rc error-lines={ $got} want={ $want}"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
