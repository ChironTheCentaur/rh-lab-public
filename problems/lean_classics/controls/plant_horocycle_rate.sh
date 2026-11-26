#!/usr/bin/env bash
# Planted control: controls/HorocycleRatePlant.lean must fail with errors at exactly lines
# { 14 19 24 29 32 } (a set comparison, not a count) and nowhere else; the 2 positive controls after them
# (phiRate_of_zeroFreeRight, T_eq_sum_G) must be accepted. No heartbeat timeouts.
#   14 mu(d) instead of mu(d)/d     19 trapezoid endpoint sign flipped     24 Dirichlet tail at s = r
#   29 rate one power better (X^(b-2+eps))     32 hypothesis b < 1 dropped
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
LEAN_CMD=${LEAN_CMD:-"lake env lean"}
$LEAN_CMD controls/HorocycleRatePlant.lean > controls/HorocycleRatePlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/HorocycleRatePlant.lean:[0-9]+:[0-9]+: error' controls/HorocycleRatePlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="14 19 24 29 32 "
timeouts=$(grep -c 'heartbeats\|timeout' controls/HorocycleRatePlant.out)
echo "rc=$rc error-lines={ $got} want={ $want} timeouts=$timeouts"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ] && [ "$timeouts" -eq 0 ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
