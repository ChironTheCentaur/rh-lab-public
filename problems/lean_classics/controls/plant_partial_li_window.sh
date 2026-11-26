#!/usr/bin/env bash
# Planted control: controls/PartialLiWindowPlant.lean must fail with errors at exactly lines { 6 8 10 12 }
# (a set comparison, not a count), and nowhere else (the retyped true statements after them must be accepted).
# Hand-written (critic path P3 rung R2).
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/PartialLiWindowPlant.lean > controls/PartialLiWindowPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/PartialLiWindowPlant.lean:[0-9]+:[0-9]+: error' controls/PartialLiWindowPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="6 8 10 12 "
echo "rc=$rc error-lines={ $got} want={ $want}"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
