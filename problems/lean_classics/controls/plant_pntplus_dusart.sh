#!/usr/bin/env bash
# Planted control: controls/PNTPlusDusartPlant.lean must fail with errors at exactly lines { 4 5 6 7 }
# (a set comparison, not a count), and nowhere else (lines 8-10, 13, 14 must be accepted).
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/PNTPlusDusartPlant.lean > controls/PNTPlusDusartPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/PNTPlusDusartPlant.lean:[0-9]+:[0-9]+: error' controls/PNTPlusDusartPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="4 5 6 7 "
echo "rc=$rc error-lines={ $got} want={ $want}"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
