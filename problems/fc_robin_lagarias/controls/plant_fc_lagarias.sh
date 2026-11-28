#!/usr/bin/env bash
# Planted control: controls/FCLagariasPlant.lean must fail with errors at exactly lines { 9 11 13 15 17 19 } (a set
# comparison, not a count), and nowhere else (the retyped true statements after them must be accepted).
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/FCLagariasPlant.lean > controls/FCLagariasPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/FCLagariasPlant.lean:[0-9]+:[0-9]+: error' controls/FCLagariasPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="9 11 13 15 17 19 "
echo "rc=$rc error-lines={ $got} want={ $want}"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
