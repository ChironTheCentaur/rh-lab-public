#!/usr/bin/env bash
# Planted control for LeanClassics.ConnesQWNLimit: controls/ConnesQWNLimitPlant.lean must fail with errors at EXACTLY the lines
# marked `expect-error` (a set comparison: the wanted set is read from the file, never typed), none of them a
# timeout, and nowhere else (the retyped true statements in part B must be accepted).
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
src=controls/ConnesQWNLimitPlant.lean
lake env lean "$src" > controls/ConnesQWNLimitPlant.out 2>&1
rc=$?
got=$(grep -oE "^$src:[0-9]+:[0-9]+: error" controls/ConnesQWNLimitPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want=$(tr -d '\r' < "$src" | grep -n -- '-- expect-error$' | cut -d: -f1 | sort -n | tr '\n' ' ')
nwant=$(printf '%s' "$want" | wc -w)
timeouts=$(grep -c 'timeout' controls/ConnesQWNLimitPlant.out)
echo "rc=$rc error-lines={ $got} want={ $want} (marked: $nwant) timeouts=$timeouts"
if [ "$rc" -ne 0 ] && [ "$nwant" -gt 0 ] && [ "$got" = "$want" ] && [ "$timeouts" -eq 0 ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
