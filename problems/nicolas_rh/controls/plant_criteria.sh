#!/usr/bin/env bash
# Planted control for Criteria: controls/CriteriaPlant.lean states five mutated claims and must
# fail with errors at exactly lines {8, 12, 16, 20, 22} (a set comparison, not a count).
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/CriteriaPlant.lean > controls/plant_criteria.out 2>&1
rc=$?
got=$(grep -oE '^controls/CriteriaPlant.lean:[0-9]+:[0-9]+: error' controls/plant_criteria.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="8 12 16 20 22 "
echo "rc=$rc error-lines={ $got} want={ $want}"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
