#!/usr/bin/env bash
# Planted control: controls/ZetaSecondMomentPlant.lean must fail with errors at exactly lines { 10 14 18 22 29 34 37 41 } (a set
# comparison, not a count), and nowhere else (the retyped true statements after them must be accepted).
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/ZetaSecondMomentPlant.lean > controls/ZetaSecondMomentPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/ZetaSecondMomentPlant.lean:[0-9]+:[0-9]+: error' controls/ZetaSecondMomentPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="10 14 18 22 29 34 37 41 "
echo "rc=$rc error-lines={ $got} want={ $want}"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
