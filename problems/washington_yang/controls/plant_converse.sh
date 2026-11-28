#!/usr/bin/env bash
# Planted control for WashingtonYang.Converse: controls/ConversePlant.lean states four mutated claims and must fail
# with errors at exactly the lines in WANT (a set comparison, not a count).
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/ConversePlant.lean > controls/plant_converse.out 2>&1
rc=$?
got=$(grep -oE '^controls/ConversePlant.lean:[0-9]+:[0-9]+: error' controls/plant_converse.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="5 8 14 16 "
echo "rc=$rc error-lines={ $got} want={ $want}"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
