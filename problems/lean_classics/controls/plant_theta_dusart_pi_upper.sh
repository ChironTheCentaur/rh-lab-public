#!/usr/bin/env bash
# Planted control: controls/ThetaDusartPiUpperPlant.lean must fail with errors at exactly lines { 5 7 9 12 }
# (a set comparison, not a count), and nowhere else (the shipped checks and statement must be accepted).
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/ThetaDusartPiUpperPlant.lean > controls/ThetaDusartPiUpperPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/ThetaDusartPiUpperPlant.lean:[0-9]+:[0-9]+: error' controls/ThetaDusartPiUpperPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="5 7 9 12 "
echo "rc=$rc error-lines={ $got} want={ $want}"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
