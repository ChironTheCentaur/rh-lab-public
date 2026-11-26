#!/usr/bin/env bash
# Planted control: controls/XiMonotoneFullPlant.lean must fail with errors at exactly lines { 8 11 15 19 22 26 } (a set
# comparison, not a count), and nowhere else (the retyped true statements after them must be accepted).
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/XiMonotoneFullPlant.lean > controls/XiMonotoneFullPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/XiMonotoneFullPlant.lean:[0-9]+:[0-9]+: error' controls/XiMonotoneFullPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="8 11 15 19 22 26 "
echo "rc=$rc error-lines={ $got} want={ $want}"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
