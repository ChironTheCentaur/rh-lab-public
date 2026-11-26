#!/usr/bin/env bash
# Planted control: controls/HorocycleH2Plant.lean must fail with errors at exactly lines
# { 15 22 27 31 37 } (a set comparison, not a count) and nowhere else; the 4 positive controls after them
# (zeroFreeRight_iff_totientRateSome, totientRateSome_of_zeroFreeRight, AV_bound, hasDerivAt_AV) must be
# accepted. No heartbeat timeouts.
#   15 rate at b/2             22 trapezoid remainder 1/16 instead of 1/8     27 Möbius bound at r/2
#   31 derivative sign flipped                                                37 assembly at r = 2
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
LEAN_CMD=${LEAN_CMD:-"lake env lean"}
$LEAN_CMD controls/HorocycleH2Plant.lean > controls/HorocycleH2Plant.out 2>&1
rc=$?
got=$(grep -oE '^controls/HorocycleH2Plant.lean:[0-9]+:[0-9]+: error' controls/HorocycleH2Plant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="15 22 27 31 37 "
timeouts=$(grep -c 'heartbeats\|timeout' controls/HorocycleH2Plant.out)
echo "rc=$rc error-lines={ $got} want={ $want} timeouts=$timeouts"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ] && [ "$timeouts" -eq 0 ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
