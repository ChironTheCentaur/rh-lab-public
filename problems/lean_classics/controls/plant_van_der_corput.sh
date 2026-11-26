#!/usr/bin/env bash
# Planted control: controls/VanDerCorputPlant.lean must fail with errors at exactly lines { 12 18 25 32 39 44 47 } (a set
# comparison, not a count), and nowhere else (the retyped true statements after them must be accepted).
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/VanDerCorputPlant.lean > controls/VanDerCorputPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/VanDerCorputPlant.lean:[0-9]+:[0-9]+: error' controls/VanDerCorputPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="12 18 25 32 39 44 47 "
echo "rc=$rc error-lines={ $got} want={ $want}"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
