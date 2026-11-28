#!/usr/bin/env bash
# Control of the control: run plant_converse.sh with one expected error line dropped (16); it must report
# CONTROL BROKEN, showing the set comparison can fail.
set -u
cd "$(dirname "$0")/.."
tmp=$(mktemp controls/plant_mut.XXXXXX.sh)
sed 's/^want="5 8 14 16 "$/want="5 8 14 "/' controls/plant_converse.sh > "$tmp"
if cmp -s "$tmp" controls/plant_converse.sh; then echo "MUTATION DID NOT APPLY"; rm -f "$tmp"; exit 1; fi
out=$(bash "$tmp"); rm -f "$tmp"
echo "$out"
if echo "$out" | tail -1 | grep -qx "CONTROL BROKEN"; then echo "PLANT CAUGHT"; exit 0; else echo "PLANT MISSED"; exit 1; fi
