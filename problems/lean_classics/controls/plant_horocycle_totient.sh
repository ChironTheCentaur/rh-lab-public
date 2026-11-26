#!/usr/bin/env bash
# Planted control: controls/HorocycleTotientPlant.lean must fail with errors at exactly lines
# { 16 20 26 31 36 } (a set comparison, not a count) and nowhere else; the 4 positive controls after them
# (zeroFreeRight_of_totientRate, zeroFreeRight_of_totientRateSome, zeta_sub_one_ne_zero,
# exists_testWeight_mellin_ne_zero) must be accepted. No heartbeat timeouts.
#   16 conclusion at b/2       20 ζ(ρ−1) ≠ 0 at ρ = −1 (ζ(−2) = 0)     26 pole term with the wrong sign
#   31 weight support may touch 0                                      36 Landau's step without Re ρ < 1
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
LEAN_CMD=${LEAN_CMD:-"lake env lean"}
$LEAN_CMD controls/HorocycleTotientPlant.lean > controls/HorocycleTotientPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/HorocycleTotientPlant.lean:[0-9]+:[0-9]+: error' controls/HorocycleTotientPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="16 20 26 31 36 "
timeouts=$(grep -c 'heartbeats\|timeout' controls/HorocycleTotientPlant.out)
echo "rc=$rc error-lines={ $got} want={ $want} timeouts=$timeouts"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ] && [ "$timeouts" -eq 0 ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
