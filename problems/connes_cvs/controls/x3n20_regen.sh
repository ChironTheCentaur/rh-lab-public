#!/usr/bin/env bash
# REGENERATION CHECK for ConnesCvS/WeilX3N20.lean: re-run controls/gen_x3n20.py (from the committed X3-2 box centre
# EntryBoxX3Data.M3) and require byte-identical output, so the committed certificate data is what the generator derives from the
# Weil matrix and nothing was edited by hand. Prints the hashes it compared. Restores the committed file either way.
set -u
cd "$(dirname "$0")/.."
f=ConnesCvS/WeilX3N20.lean
j=controls/gen_x3n20.json
keep=$(mktemp -d); cp $f $keep/lean; cp $j $keep/json
echo "committed sha256 $(sha256sum $f | cut -d' ' -f1)  $f"
python3 controls/gen_x3n20.py > /dev/null; grc=$?
echo "regenerated sha256 $(sha256sum $f | cut -d' ' -f1)  (generator rc=$grc)"
ok=1
cmp -s $f $keep/lean || ok=0
cmp -s $j $keep/json || ok=0
cp $keep/lean $f; cp $keep/json $j
if [ $grc -eq 0 ] && [ $ok -eq 1 ]; then echo "X3N20 REGEN: IDENTICAL"; exit 0; fi
echo "X3N20 REGEN: DIFFERS"; exit 1
