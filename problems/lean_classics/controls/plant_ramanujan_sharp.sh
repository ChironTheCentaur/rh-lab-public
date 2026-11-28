#!/usr/bin/env bash
# Planted control (Ramanujan 7/8, RamanujanSharp): controls/RamanujanSharpPlant.lean must fail with errors at exactly lines
# { 14 18 22 24 } (a set comparison, not a count), and nowhere else (ok1 at line 6 accepted). Regenerate the .lean with hand-written; update want if edited.
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/RamanujanSharpPlant.lean > controls/RamanujanSharpPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/RamanujanSharpPlant.lean:[0-9]+:[0-9]+: error' controls/RamanujanSharpPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="14 18 22 24 "
echo "rc=$rc error-lines={ $got} want={ $want}"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
