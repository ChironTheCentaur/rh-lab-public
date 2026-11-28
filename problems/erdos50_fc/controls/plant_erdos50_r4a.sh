#!/usr/bin/env bash
# Planted control: controls/Erdos50R4aPlant.lean must fail with errors at exactly lines { 6 7 8 9 10 11 12 13 14 15 16 17 } (a set
# comparison, not a count), and nowhere else (the true restatements after them must be accepted).
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/Erdos50R4aPlant.lean > controls/Erdos50R4aPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/Erdos50R4aPlant.lean:[0-9]+:[0-9]+: error' controls/Erdos50R4aPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="6 7 8 9 10 11 12 13 14 15 16 17 "
echo "rc=$rc error-lines={ $got} want={ $want}"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
