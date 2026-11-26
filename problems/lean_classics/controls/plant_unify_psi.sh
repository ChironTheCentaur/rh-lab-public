#!/usr/bin/env bash
# Planted control: controls/UnifyPsiPlant.lean must fail with errors at exactly lines { 9 13 18 22 27 32 37 42 46 50 54 58 62 66 70 } (a set
# comparison, not a count), and nowhere else (the retyped true statements after them must be accepted).
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/UnifyPsiPlant.lean > controls/UnifyPsiPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/UnifyPsiPlant.lean:[0-9]+:[0-9]+: error' controls/UnifyPsiPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="9 13 18 22 27 32 37 42 46 50 54 58 62 66 70 "
echo "rc=$rc error-lines={ $got} want={ $want}"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
