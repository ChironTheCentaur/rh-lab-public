#!/usr/bin/env bash
# Planted control (Ramanujan L4): controls/RamanujanNumericsPlant.lean must fail with errors at exactly lines
# { 58 82 84 } (a set comparison, not a count), and nowhere else (ok1 at line 7 accepted). Regenerate the .lean with scripts/ramanujan_numerics/gen_plant.py.
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/RamanujanNumericsPlant.lean > controls/RamanujanNumericsPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/RamanujanNumericsPlant.lean:[0-9]+:[0-9]+: error' controls/RamanujanNumericsPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="58 82 84 "
echo "rc=$rc error-lines={ $got} want={ $want}"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
