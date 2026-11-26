#!/usr/bin/env bash
# Planted control: controls/HorocycleZagierPlant.lean must fail with errors at exactly lines
# { 12 16 19 23 26 } (a set comparison, not a count) and nowhere else; the positive controls after them
# (riemannHypothesis_iff_horoRateY, horoRateY_iff_zeroAbscissa_le) must be accepted. No heartbeat timeouts.
#   12 alpha = 1 - b   16 Theta <= 1 - alpha   19 RH at 1/2   23 X^{-beta}   26 endpoint 3/4 included
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
LEAN_CMD=${LEAN_CMD:-"lake env lean"}
$LEAN_CMD controls/HorocycleZagierPlant.lean > controls/HorocycleZagierPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/HorocycleZagierPlant.lean:[0-9]+:[0-9]+: error' controls/HorocycleZagierPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="12 16 19 23 26 "
timeouts=$(grep -c 'heartbeats\|timeout' controls/HorocycleZagierPlant.out)
echo "rc=$rc error-lines={ $got} want={ $want} timeouts=$timeouts"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ] && [ "$timeouts" -eq 0 ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
