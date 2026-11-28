#!/usr/bin/env bash
# Planted control: controls/Erdos50FCPlant.lean must fail with errors at exactly lines { 7 9 12 15 18 20 23 24 } (a set
# comparison, not a count), and nowhere else (the true restatements after them must be accepted).
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/Erdos50FCPlant.lean > controls/Erdos50FCPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/Erdos50FCPlant.lean:[0-9]+:[0-9]+: error' controls/Erdos50FCPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="7 9 12 15 18 20 23 24 "
echo "rc=$rc error-lines={ $got} want={ $want}"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
