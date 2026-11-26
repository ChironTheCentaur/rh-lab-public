#!/usr/bin/env bash
# REGENERATION CHECK for rung XL-6: rerun controls/gen_count_x3.py (inputs: the XL-3 centres in EntryBoxX3BigData.lean)
# into a scratch directory and require every generated file to be byte-identical to the committed one. Planted: a copy
# of CountX3Data.lean with one digit of the packed L rows changed MUST be reported as differing.
set -u
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
OUTDIR=$tmp python3 -I controls/gen_count_x3.py --write > /dev/null || { echo "COUNTX3 REGEN: GENERATOR FAILED"; exit 1; }
files="CountX3Data CountX3Chk0 CountX3Chk1 CountX3Chk2 CountX3Chk3 CountX3Chk4"
want=$(echo $files | wc -w)
same=0; diff=0
for f in $files; do
  if cmp -s "$tmp/$f.lean" "ConnesCvS/$f.lean"; then same=$((same+1)); else diff=$((diff+1)); echo "DIFFERS: $f"; fi
done
python3 - "$tmp/CountX3Data.lean" <<'PY'
import re, sys
p = sys.argv[1]; t = open(p).read()
m = re.search(r"def LrP : List ℕ := \[(\d)", t)
i = m.start(1); t = t[:i] + str((int(t[i]) + 1) % 10) + t[i + 1:]
open(p, "w").write(t)
PY
if cmp -s "$tmp/CountX3Data.lean" ConnesCvS/CountX3Data.lean; then plant="NOT CAUGHT"; else plant="CAUGHT"; fi
echo "regenerated $same of $want Lean files byte-identical, $diff differ; planted L digit: $plant"
if [ $diff -eq 0 ] && [ $same -eq 6 ] && [ "$want" -eq 6 ] && [ "$plant" = CAUGHT ]; then
  echo "COUNTX3 REGEN: IDENTICAL (6 of 6), PLANT CAUGHT"; exit 0; fi
echo "COUNTX3 REGEN: FAILED"; exit 1
