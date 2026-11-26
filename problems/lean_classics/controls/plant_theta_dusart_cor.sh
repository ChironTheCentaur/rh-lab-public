#!/usr/bin/env bash
# Planted control: controls/ThetaDusartCorPlant.lean must fail with errors at exactly lines { 6 9 12 }
# (a set comparison, not a count), and nowhere else (the two shipped statements must be accepted).
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/ThetaDusartCorPlant.lean > controls/ThetaDusartCorPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/ThetaDusartCorPlant.lean:[0-9]+:[0-9]+: error' controls/ThetaDusartCorPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="6 9 12 "
echo "rc=$rc error-lines={ $got} want={ $want}"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
