#!/usr/bin/env bash
# Planted control (Ramanujan L1): controls/RamanujanCriterionPlant.lean must fail with errors at exactly lines
# { 7 9 11 13 15 19 } (a set comparison, not a count), and nowhere else (ok1 at line 5, ok2 at line 17 accepted).
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/RamanujanCriterionPlant.lean > controls/RamanujanCriterionPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/RamanujanCriterionPlant.lean:[0-9]+:[0-9]+: error' controls/RamanujanCriterionPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="7 9 11 13 15 19 "
echo "rc=$rc error-lines={ $got} want={ $want}"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
