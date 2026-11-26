#!/usr/bin/env bash
# REGENERATION CHECK for rung X3-2: rerun both generators (controls/gen_entry_freq_x3.py, controls/gen_entry_box_x3.py,
# each re-evaluating its Lean generator) into a scratch directory and require every generated file to be byte-identical
# to the committed one. Planted: a copy of EntryBoxX3Data.lean with one centre digit changed MUST be reported as
# differing (so the comparison can fail).
set -u
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
OUTDIR=$tmp python3 controls/gen_entry_freq_x3.py || { echo "ENTRYBOXX3 REGEN: GENERATOR FAILED"; exit 1; }
OUTDIR=$tmp python3 controls/gen_entry_box_x3.py || { echo "ENTRYBOXX3 REGEN: GENERATOR FAILED"; exit 1; }
files="EntryFreqX3V1a EntryFreqX3V1b EntryFreqX3V1c EntryFreqX3V2a EntryFreqX3V2b EntryFreqX3V2c EntryFreqX3V3a EntryFreqX3V3b EntryFreqX3V3c EntryFreqX3Tab EntryBoxX3Data EntryBoxX3Rows1 EntryBoxX3Rows2 EntryBoxX3Rows3 ClosedX3Box"
same=0; diff=0
for f in $files; do
  if cmp -s "$tmp/$f.lean" "ConnesCvS/$f.lean"; then same=$((same+1)); else diff=$((diff+1)); echo "DIFFERS: $f"; fi
done
cmp -s "$tmp/gen_entry_box_x3.json" controls/gen_entry_box_x3.json || { diff=$((diff+1)); echo "DIFFERS: gen_entry_box_x3.json"; }
# planted: one digit of the centre changed
python3 - "$tmp/EntryBoxX3Data.lean" <<'PY'
import re, sys
p = sys.argv[1]; t = open(p).read()
m = re.search(r"def M3 : List \(List ℤ\) :=\s*\[\[(-?)(\d)", t)
i = m.start(2); t = t[:i] + str((int(t[i]) + 1) % 10) + t[i + 1:]
open(p, "w").write(t)
PY
if cmp -s "$tmp/EntryBoxX3Data.lean" ConnesCvS/EntryBoxX3Data.lean; then plant="NOT CAUGHT"; else plant="CAUGHT"; fi
echo "regenerated $same of 15 Lean files byte-identical, $diff differ; planted centre digit: $plant"
if [ $diff -eq 0 ] && [ $same -eq 15 ] && [ "$plant" = CAUGHT ]; then echo "ENTRYBOXX3 REGEN: IDENTICAL (15 of 15 + json), PLANT CAUGHT"; exit 0; fi
echo "ENTRYBOXX3 REGEN: FAILED"; exit 1
