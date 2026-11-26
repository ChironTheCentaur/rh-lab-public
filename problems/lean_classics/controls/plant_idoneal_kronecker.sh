#!/usr/bin/env bash
# Planted control: controls/IdonealKroneckerPlant.lean must fail with errors at exactly lines { 8 10 14 18 } (the
# proof-term line of each of the 4 near misses; a set comparison, not a count), and nowhere else (the 3 positive
# controls after them, kroneckerChar_odd, classNumberFormulaForms_of, idoneal_mem_list65_of_dirichlet, must be accepted). Each failure
# must be a type mismatch, not a heartbeat timeout.
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/IdonealKroneckerPlant.lean > controls/IdonealKroneckerPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/IdonealKroneckerPlant.lean:[0-9]+:[0-9]+: error' controls/IdonealKroneckerPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="8 10 14 18 "
timeouts=$(grep -c 'heartbeats\|timeout' controls/IdonealKroneckerPlant.out)
echo "rc=$rc error-lines={ $got} want={ $want} timeouts=$timeouts"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ] && [ "$timeouts" -eq 0 ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
