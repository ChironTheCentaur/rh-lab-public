#!/usr/bin/env bash
# Planted control (Ramanujan L2): controls/ThetaBudgetRPlant.lean must fail with errors at exactly lines
# { 30 32 34 } (a set comparison, not a count), and nowhere else (ok1 line 5, ok2 line 36 accepted; bad1 = the closing tactic with K below the constant part, red at its linarith, line 30).
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/ThetaBudgetRPlant.lean > controls/ThetaBudgetRPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/ThetaBudgetRPlant.lean:[0-9]+:[0-9]+: error' controls/ThetaBudgetRPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="30 32 34 "
echo "rc=$rc error-lines={ $got} want={ $want}"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
