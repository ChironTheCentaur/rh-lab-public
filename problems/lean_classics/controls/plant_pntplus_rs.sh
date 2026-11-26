#!/usr/bin/env bash
# Planted control for RS Theorem 12 (PNT+ ready pack part 2): controls/PNTPlusRSPlant.lean must fail with errors at
# exactly lines { 6 7 8 9 10 11 } (a set comparison, not a count) and be accepted at lines 12-14.
# 6 prime count +1 (gw re-walk), 7 T one unit short, 8 log bound short by 1e-6, 9 square root one too small,
# 10 margin gone (T = c0 a), 11 low walk with A/B = 2.825882 < e^{psi(113)/113} = 2.8258821...; 12 the true chunk 716,
# 13 A/B = 2.825884 (just above, so 113 passes), 14 the real A/B.
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/PNTPlusRSPlant.lean > controls/PNTPlusRSPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/PNTPlusRSPlant.lean:[0-9]+:[0-9]+: error' controls/PNTPlusRSPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="6 7 8 9 10 11 "
echo "rc=$rc error-lines={ $got} want={ $want}"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
