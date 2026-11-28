#!/usr/bin/env bash
# R2 planted control: controls/LocalPlant.lean must fail with errors at exactly lines { 5 7 9 } (a set comparison,
# not a count), and nowhere else (the true statements on lines 11, 13, 15 must be accepted).
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/LocalPlant.lean > controls/LocalPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/LocalPlant.lean:[0-9]+:[0-9]+: error' controls/LocalPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="5 7 9 "
echo "rc=$rc error-lines={ $got} want={ $want}"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
