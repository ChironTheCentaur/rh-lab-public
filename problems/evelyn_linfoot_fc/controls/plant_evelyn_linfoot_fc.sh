#!/usr/bin/env bash
# Planted control: controls/EvelynLinfootFCPlant.lean must fail with errors at exactly lines { 7 11 15 } (a set
# comparison, not a count), and nowhere else (the true restatement after them must be accepted).
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/EvelynLinfootFCPlant.lean > controls/EvelynLinfootFCPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/EvelynLinfootFCPlant.lean:[0-9]+:[0-9]+: error' controls/EvelynLinfootFCPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="7 11 15 "
echo "rc=$rc error-lines={ $got} want={ $want}"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
