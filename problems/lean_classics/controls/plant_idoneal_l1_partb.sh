#!/usr/bin/env bash
# Planted control: controls/IdonealL1PartBPlant.lean must fail with errors at exactly lines { 12 16 20 23 } (the
# proof-term line of each of the 4 near misses; a set comparison, not a count), and nowhere else (the 2 positive
# controls after them, the true statements of re_logDeriv_completedLSym_ofReal and hadamardReChi_of_tsum, must be accepted). Each failure
# must be a type mismatch, not a heartbeat timeout.
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/IdonealL1PartBPlant.lean > controls/IdonealL1PartBPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/IdonealL1PartBPlant.lean:[0-9]+:[0-9]+: error' controls/IdonealL1PartBPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="12 16 20 23 "
timeouts=$(grep -c 'heartbeats\|timeout' controls/IdonealL1PartBPlant.out)
echo "rc=$rc error-lines={ $got} want={ $want} timeouts=$timeouts"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ] && [ "$timeouts" -eq 0 ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
