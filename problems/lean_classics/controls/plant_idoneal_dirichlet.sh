#!/usr/bin/env bash
# Planted control: controls/IdonealDirichletPlant.lean must fail with errors at exactly lines { 12 18 22 26 } (the
# proof-term line of each of the 4 near misses; a set comparison, not a count), and nowhere else (the 3 positive
# controls after them, analytic_lower, dirichletLower_at, idoneal_mem_list65_of_split, must be accepted). Each failure
# must be a type mismatch, not a heartbeat timeout.
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/IdonealDirichletPlant.lean > controls/IdonealDirichletPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/IdonealDirichletPlant.lean:[0-9]+:[0-9]+: error' controls/IdonealDirichletPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="12 18 22 26 "
timeouts=$(grep -c 'heartbeats\|timeout' controls/IdonealDirichletPlant.out)
echo "rc=$rc error-lines={ $got} want={ $want} timeouts=$timeouts"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ] && [ "$timeouts" -eq 0 ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
