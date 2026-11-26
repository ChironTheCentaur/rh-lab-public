#!/usr/bin/env bash
# Planted control: controls/IdonealGeomPlant.lean must fail with errors at exactly lines { 13 18 22 25 } (the
# proof-term line of each of the 4 near misses; a set comparison, not a count), and nowhere else (the 3 positive
# controls after them, tendsto_card_qf_le, geometricCount, idoneal_mem_list65_of_repLower, must be accepted). Each failure
# must be a type mismatch, not a heartbeat timeout.
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/IdonealGeomPlant.lean > controls/IdonealGeomPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/IdonealGeomPlant.lean:[0-9]+:[0-9]+: error' controls/IdonealGeomPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="13 18 22 25 "
timeouts=$(grep -c 'heartbeats\|timeout' controls/IdonealGeomPlant.out)
echo "rc=$rc error-lines={ $got} want={ $want} timeouts=$timeouts"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ] && [ "$timeouts" -eq 0 ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
