#!/usr/bin/env bash
# Planted control: controls/IdonealConductorPlant.lean must fail with errors at exactly lines { 9 12 15 19 } (the
# proof-term line of each of the 4 near misses; a set comparison, not a count), and nowhere else (the 3 positive
# controls after them, sq_dvd_of_not_dvd_conductor, idoneal_lt_d0_of_dirichlet', idoneal_mem_list65_of_dirichlet', must be accepted). Each failure
# must be a type mismatch, not a heartbeat timeout.
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/IdonealConductorPlant.lean > controls/IdonealConductorPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/IdonealConductorPlant.lean:[0-9]+:[0-9]+: error' controls/IdonealConductorPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="9 12 15 19 "
timeouts=$(grep -c 'heartbeats\|timeout' controls/IdonealConductorPlant.out)
echo "rc=$rc error-lines={ $got} want={ $want} timeouts=$timeouts"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ] && [ "$timeouts" -eq 0 ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
