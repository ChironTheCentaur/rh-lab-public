#!/usr/bin/env bash
# Planted control for OmegaPlus/Transfer: controls/OmegaPlusPlant.lean states four mutated claims and must
# fail with errors at exactly lines {6, 9, 13, 17} (a set comparison, not a count).
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/OmegaPlusPlant.lean > controls/plant_omega.out 2>&1
rc=$?
got=$(grep -oE '^controls/OmegaPlusPlant.lean:[0-9]+:[0-9]+: error' controls/plant_omega.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="6 9 13 17 "
echo "rc=$rc error-lines={ $got} want={ $want}"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
