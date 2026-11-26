#!/usr/bin/env bash
# Planted control: controls/IdonealListPlant.lean must fail with errors at exactly lines { 11 13 16 18 } (the
# proof-term line of each of the 4 near misses; a set comparison, not a count), and nowhere else (the 2 positive
# controls after them, the true statements of idoneal_lt_d0 and idoneal_mem_list65, must be accepted). Each failure
# must be a type mismatch, not a heartbeat timeout.
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/IdonealListPlant.lean > controls/IdonealListPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/IdonealListPlant.lean:[0-9]+:[0-9]+: error' controls/IdonealListPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="11 13 16 18 "
timeouts=$(grep -c 'heartbeats\|timeout' controls/IdonealListPlant.out)
echo "rc=$rc error-lines={ $got} want={ $want} timeouts=$timeouts"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ] && [ "$timeouts" -eq 0 ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
