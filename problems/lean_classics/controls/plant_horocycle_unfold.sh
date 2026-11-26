#!/usr/bin/env bash
# Planted control: controls/HorocycleUnfoldPlant.lean must fail with errors at exactly lines
# { 14 19 23 28 32 } (a set comparison, not a count) and nowhere else; the 2 positive controls after them
# (integral_Eh_X, unfold_c) must be accepted. No heartbeat timeouts.
#   14 coprime-residue count c instead of φ(c)    19 identity coset ψ(y) dropped    23 rescale by y, not √y
#   28 prefactor X instead of X⁻¹                  32 support may touch 0 (a = 0)
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
LEAN_CMD=${LEAN_CMD:-"lake env lean"}
$LEAN_CMD controls/HorocycleUnfoldPlant.lean > controls/HorocycleUnfoldPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/HorocycleUnfoldPlant.lean:[0-9]+:[0-9]+: error' controls/HorocycleUnfoldPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="14 19 23 28 32 "
timeouts=$(grep -c 'heartbeats\|timeout' controls/HorocycleUnfoldPlant.out)
echo "rc=$rc error-lines={ $got} want={ $want} timeouts=$timeouts"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ] && [ "$timeouts" -eq 0 ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
