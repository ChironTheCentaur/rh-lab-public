#!/usr/bin/env bash
# Planted control: controls/HorocycleConversePlant.lean must fail with errors at exactly lines
# { 12 16 19 23 } (a set comparison, not a count) and nowhere else; the positive control after them
# (zeroFreeRight_iff_phiRate) must be accepted. No heartbeat timeouts.
#   12 hypothesis 0 <= b dropped     16 dilation factor 1 - 2^{-rho}     19 Re rho = 1 allowed     23 dilation sign flipped
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
LEAN_CMD=${LEAN_CMD:-"lake env lean"}
$LEAN_CMD controls/HorocycleConversePlant.lean > controls/HorocycleConversePlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/HorocycleConversePlant.lean:[0-9]+:[0-9]+: error' controls/HorocycleConversePlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="12 16 19 23 "
timeouts=$(grep -c 'heartbeats\|timeout' controls/HorocycleConversePlant.out)
echo "rc=$rc error-lines={ $got} want={ $want} timeouts=$timeouts"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ] && [ "$timeouts" -eq 0 ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
