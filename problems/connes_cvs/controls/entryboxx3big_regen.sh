#!/usr/bin/env bash
# REGENERATION CHECK for rung XL-3: rerun both generators (controls/gen_entry_freq_x3_big.py,
# controls/gen_entry_box_x3_big.py, each re-evaluating its Lean generator) into a scratch directory and require every
# generated file to be byte-identical to the committed one. Planted: a copy of EntryBoxX3BigData.lean with one centre
# digit changed MUST be reported as differing (so the comparison can fail).
set -u
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
OUTDIR=$tmp python3 controls/gen_entry_freq_x3_big.py || { echo "ENTRYBOXX3BIG REGEN: GENERATOR FAILED"; exit 1; }
OUTDIR=$tmp python3 controls/gen_entry_box_x3_big.py || { echo "ENTRYBOXX3BIG REGEN: GENERATOR FAILED"; exit 1; }
files=""
for s in 1 2 3; do for p in a b c d e f g h i j; do files="$files EntryFreqX3W$s$p"; done; done
files="$files EntryFreqX3BigTab EntryBoxX3BigData EntryBoxX3BigChk1 EntryBoxX3BigChk2 EntryBoxX3BigChk3 EntryBoxX3BigChk4"
want=$(echo $files | wc -w)
same=0; diff=0
for f in $files; do
  if cmp -s "$tmp/$f.lean" "ConnesCvS/$f.lean"; then same=$((same+1)); else diff=$((diff+1)); echo "DIFFERS: $f"; fi
done
cmp -s "$tmp/gen_entry_box_x3_big.json" controls/gen_entry_box_x3_big.json || { diff=$((diff+1)); echo "DIFFERS: gen_entry_box_x3_big.json"; }
# planted: one digit of the first b centre changed
python3 - "$tmp/EntryBoxX3BigData.lean" <<'PY'
import re, sys
p = sys.argv[1]; t = open(p).read()
m = re.search(r"def bM : List ℤ :=\s*\[(-?)(\d)", t)
i = m.start(2); t = t[:i] + str((int(t[i]) + 1) % 10) + t[i + 1:]
open(p, "w").write(t)
PY
if cmp -s "$tmp/EntryBoxX3BigData.lean" ConnesCvS/EntryBoxX3BigData.lean; then plant="NOT CAUGHT"; else plant="CAUGHT"; fi
echo "regenerated $same of $want Lean files byte-identical, $diff differ; planted centre digit: $plant"
if [ $diff -eq 0 ] && [ $same -eq 36 ] && [ "$want" -eq 36 ] && [ "$plant" = CAUGHT ]; then
  echo "ENTRYBOXX3BIG REGEN: IDENTICAL (36 of 36 + json), PLANT CAUGHT"; exit 0; fi
echo "ENTRYBOXX3BIG REGEN: FAILED"; exit 1
