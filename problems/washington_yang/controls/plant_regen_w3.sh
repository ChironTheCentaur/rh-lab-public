#!/usr/bin/env bash
# Control of the regen check: change one digit of row 10's slope; w3_regen_check.sh must fail naming Row10.lean.
set -u
cd "$(dirname "$0")/.."
f=WashingtonYang/Finite/Rows/Row10.lean
bak=$(mktemp)
cp "$f" "$bak"
sed -i -E '0,/lambda := \(([0-9])/s//lambda := (9\1/' "$f"
cmp -s "$f" "$bak" && { cp "$bak" "$f"; rm -f "$bak"; echo "MUTATION DID NOT APPLY"; exit 1; }
out=$(bash scripts/w3_regen_check.sh 2>&1); cp "$bak" "$f"; rm -f "$bak"
echo "$out"
if echo "$out" | grep -q "DIFFERS: $f" && echo "$out" | tail -1 | grep -qx "REGEN DIFFERS"; then echo "PLANT CAUGHT"; exit 0; else echo "PLANT MISSED"; exit 1; fi
