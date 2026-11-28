#!/bin/bash
# R5b production: V law once, then 24 windows of width 2^-14 at lattice 2^-30, 3 in parallel.
# Windows: K0 = sorted random.Random(50).sample(range(819, 19661), 24)  (u0 = K0 * 2^-14 in [0.05, 1.2]).
set -euo pipefail
BIN=$1; OUT=$2; mkdir -p "$OUT"
D=30; J0=14; z=97; Q=1000000; P=12000000000; c=11; cT=10
[ -f "$OUT/vlaw.bin" ] || "$BIN" vlaw $D $Q $P $c "$OUT/vlaw.bin" | tee "$OUT/vlaw.log"
KS=$(python3 -I -c "import random; print(' '.join(map(str, sorted(random.Random(50).sample(range(819, 19661), 24)))))")
echo "$KS" > "$OUT/windows.txt"
for K in $KS; do echo $K; done | xargs -P 3 -I{} sh -c "[ -f '$OUT/w{}.json' ] || '$BIN' win $D $J0 {} $z $Q $c $cT $P '$OUT/vlaw.bin' '$OUT/w{}' >> '$OUT/win.log'"
sha256sum "$OUT"/*.bin "$OUT"/*.json > "$OUT/SHA256SUMS"
