#!/usr/bin/env bash
# Planted control: controls/HorocycleLevelPlant.lean must fail with errors at exactly lines
# { 14 20 26 31 35 } (a set comparison, not a count) and nowhere else; the positive control after them
# (zeroFreeRight_iff_horoRate) must be accepted. No heartbeat timeouts.
#   14 hypothesis 0 <= b dropped   20 Beta factor B(q,1)   26 wedge factor (4^p+1)/p   31 IBP sign   35 factor 1/2 dropped
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
LEAN_CMD=${LEAN_CMD:-"lake env lean"}
$LEAN_CMD controls/HorocycleLevelPlant.lean > controls/HorocycleLevelPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/HorocycleLevelPlant.lean:[0-9]+:[0-9]+: error' controls/HorocycleLevelPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="14 20 26 31 35 "
timeouts=$(grep -c 'heartbeats\|timeout' controls/HorocycleLevelPlant.out)
echo "rc=$rc error-lines={ $got} want={ $want} timeouts=$timeouts"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ] && [ "$timeouts" -eq 0 ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
