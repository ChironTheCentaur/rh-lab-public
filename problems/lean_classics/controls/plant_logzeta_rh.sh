#!/usr/bin/env bash
# Planted control: controls/LogZetaRHPlant.lean must fail with errors at exactly lines { 8 11 14 21 24 26 30 } (a set
# comparison, not a count), and nowhere else (the retyped true statements after them must be accepted).
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/LogZetaRHPlant.lean > controls/LogZetaRHPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/LogZetaRHPlant.lean:[0-9]+:[0-9]+: error' controls/LogZetaRHPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="8 11 14 21 24 26 30 "
echo "rc=$rc error-lines={ $got} want={ $want}"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
