#!/usr/bin/env bash
# Planted control: controls/ThetaDusartPiSmallPlant.lean must fail with errors at exactly lines { 5 7 10 }
# (a set comparison, not a count), and nowhere else (the two shipped statements must be accepted).
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/ThetaDusartPiSmallPlant.lean > controls/ThetaDusartPiSmallPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/ThetaDusartPiSmallPlant.lean:[0-9]+:[0-9]+: error' controls/ThetaDusartPiSmallPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="5 7 10 "
echo "rc=$rc error-lines={ $got} want={ $want}"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
