#!/usr/bin/env bash
# Planted control: controls/IdonealL1Plant.lean must fail with errors at exactly lines { 15 20 25 30 35 41 } (the
# proof-term line of each of the 6 near misses; a set comparison, not a count), and nowhere else (the 2 positive
# controls after them, the true statements of log_L_one_ge and log_L_one_ge_of_oai, must be accepted). Each failure
# must be a type mismatch, not a heartbeat timeout.
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/IdonealL1Plant.lean > controls/IdonealL1Plant.out 2>&1
rc=$?
got=$(grep -oE '^controls/IdonealL1Plant.lean:[0-9]+:[0-9]+: error' controls/IdonealL1Plant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="15 20 25 30 35 41 "
timeouts=$(grep -c 'heartbeats\|timeout' controls/IdonealL1Plant.out)
echo "rc=$rc error-lines={ $got} want={ $want} timeouts=$timeouts"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ] && [ "$timeouts" -eq 0 ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
