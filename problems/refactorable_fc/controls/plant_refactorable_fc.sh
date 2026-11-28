#!/usr/bin/env bash
# Planted control: controls/RefactorableFCPlant.lean must fail with errors at exactly lines { 6 10 13 30 35 46 50 } (a set comparison,
# not a count), and nowhere else (the true restatement after them must be accepted).
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/RefactorableFCPlant.lean > controls/RefactorableFCPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/RefactorableFCPlant.lean:[0-9]+:[0-9]+: error' controls/RefactorableFCPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="6 10 13 30 35 46 50 "
echo "rc=$rc error-lines={ $got} want={ $want}"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
