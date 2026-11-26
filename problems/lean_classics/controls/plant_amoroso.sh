#!/usr/bin/env bash
# Planted control: controls/AmorosoPlant.lean must fail with errors at exactly lines { 9 11 14 17 20 23 26 29 } (a set
# comparison, not a count), and nowhere else (the retyped true statements after them must be accepted).
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/AmorosoPlant.lean > controls/AmorosoPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/AmorosoPlant.lean:[0-9]+:[0-9]+: error' controls/AmorosoPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="9 11 14 17 20 23 26 29 "
echo "rc=$rc error-lines={ $got} want={ $want}"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
