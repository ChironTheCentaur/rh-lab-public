#!/usr/bin/env bash
# Planted control: controls/HorocycleRateCorPlant.lean must fail with errors at exactly lines
# { 16 20 25 } (a set comparison, not a count) and nowhere else; the positive control after them
# (horocycle_rate) must be accepted. No heartbeat timeouts.
#   16 rate one power better (X^(b-3+eps))     20 support of psi reaching 0 (a = 0)     25 psi only continuous
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
LEAN_CMD=${LEAN_CMD:-"lake env lean"}
$LEAN_CMD controls/HorocycleRateCorPlant.lean > controls/HorocycleRateCorPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/HorocycleRateCorPlant.lean:[0-9]+:[0-9]+: error' controls/HorocycleRateCorPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="16 20 25 "
timeouts=$(grep -c 'heartbeats\|timeout' controls/HorocycleRateCorPlant.out)
echo "rc=$rc error-lines={ $got} want={ $want} timeouts=$timeouts"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ] && [ "$timeouts" -eq 0 ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
