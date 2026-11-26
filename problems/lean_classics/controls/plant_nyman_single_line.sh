#!/usr/bin/env bash
# Planted control: controls/NymanSingleLinePlant.lean must fail with errors at exactly lines { 7 9 11 13 15 17 19 21 23 } (a
# set comparison, not a count), and nowhere else (the retyped true statements after them must be accepted).
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/NymanSingleLinePlant.lean > controls/NymanSingleLinePlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/NymanSingleLinePlant.lean:[0-9]+:[0-9]+: error' controls/NymanSingleLinePlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="7 9 11 13 15 17 19 21 23 "
echo "rc=$rc error-lines={ $got} want={ $want}"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
