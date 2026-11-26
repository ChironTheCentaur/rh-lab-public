#!/usr/bin/env bash
# Planted control: controls/IdonealCoverPlant.lean must fail with errors at exactly lines { 9 22 31 35 } (one per false
# near miss: a term enclosure below the truth, the margin at log d0 = 27.1, psi(25/24) <= -0.51,
# log(Z2lo/Z1hi) >= -2.1238; a set comparison, not a count), and nowhere else (positive controls: the cover theorem
# and a true enclosure must be accepted). No failure may be a heartbeat timeout.
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/IdonealCoverPlant.lean > controls/IdonealCoverPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/IdonealCoverPlant.lean:[0-9]+:[0-9]+: error' controls/IdonealCoverPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="9 22 31 35 "
timeouts=$(grep -c 'heartbeats\|timeout' controls/IdonealCoverPlant.out)
echo "rc=$rc error-lines={ $got} want={ $want} timeouts=$timeouts"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ] && [ "$timeouts" -eq 0 ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
