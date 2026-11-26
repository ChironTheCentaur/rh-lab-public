#!/usr/bin/env bash
# Planted control: controls/IdonealL1PartBFarPlant.lean must fail with errors at exactly lines { 11 14 17 20 } (the
# proof-term line of each of the 4 near misses; a set comparison, not a count), and nowhere else (the 2 positive
# controls after them, the true statements of norm_logDeriv_completedLSym_le_far and norm_logDeriv_LFunction_le_far, must be accepted). Each failure
# must be a type mismatch, not a heartbeat timeout.
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/IdonealL1PartBFarPlant.lean > controls/IdonealL1PartBFarPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/IdonealL1PartBFarPlant.lean:[0-9]+:[0-9]+: error' controls/IdonealL1PartBFarPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="11 14 17 20 "
timeouts=$(grep -c 'heartbeats\|timeout' controls/IdonealL1PartBFarPlant.out)
echo "rc=$rc error-lines={ $got} want={ $want} timeouts=$timeouts"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ] && [ "$timeouts" -eq 0 ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
