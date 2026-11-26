#!/usr/bin/env bash
# Planted control for the finite certificate and the closing inequality: controls/NicolasRHPlant.lean
# must fail with errors at exactly lines {9, 13, 24} (a set comparison, not a count).
# Lines 9 and 13 must fail because the kernel evaluates the Bool to `false` (message
# "application type mismatch ... true = true"), not for any other reason.
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/NicolasRHPlant.lean > controls/plant.out 2>&1
rc=$?
got=$(grep -oE '^controls/NicolasRHPlant.lean:[0-9]+:[0-9]+: error' controls/plant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="9 13 24 "
kern=$(grep -c 'kernel) application type mismatch' controls/plant.out)
echo "rc=$rc error-lines={ $got} want={ $want} kernel-false=$kern"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ] && [ "$kern" -eq 2 ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
