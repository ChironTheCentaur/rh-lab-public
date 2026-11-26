#!/usr/bin/env bash
# Planted control: controls/IdonealL1PartBTsumPlant.lean must fail with errors at exactly lines { 11 16 23 29 } (the
# proof-term line of each of the 4 near misses; a set comparison, not a count), and nowhere else (the 3 positive
# controls after them, hadamardReChi_of_primitive_odd, reLogDerivLSymTsum_holds, log_L_one_ge_of_oai_primitive_odd, must be accepted). Each failure
# must be a type mismatch, not a heartbeat timeout.
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/IdonealL1PartBTsumPlant.lean > controls/IdonealL1PartBTsumPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/IdonealL1PartBTsumPlant.lean:[0-9]+:[0-9]+: error' controls/IdonealL1PartBTsumPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="11 16 23 29 "
timeouts=$(grep -c 'heartbeats\|timeout' controls/IdonealL1PartBTsumPlant.out)
echo "rc=$rc error-lines={ $got} want={ $want} timeouts=$timeouts"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ] && [ "$timeouts" -eq 0 ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
