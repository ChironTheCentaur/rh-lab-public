#!/usr/bin/env bash
# Planted control (Ramanujan L3): controls/RamanujanAPlant.lean must fail with errors at exactly lines
# { 20 32 35 } (a set comparison, not a count), and nowhere else (ok1 at line 4 accepted).
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/RamanujanAPlant.lean > controls/RamanujanAPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/RamanujanAPlant.lean:[0-9]+:[0-9]+: error' controls/RamanujanAPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="20 32 35 "
echo "rc=$rc error-lines={ $got} want={ $want}"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
