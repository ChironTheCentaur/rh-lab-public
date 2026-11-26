#!/usr/bin/env bash
# PASS iff (1) plant.sh is RED AS PLANTED, (2) in erase-inst mode no OpenAI definition and no non-auxiliary root
# (bridge statement) differs between problems/hecke_bridge (Mathlib d13f23b7) and lean_classics' copy (Mathlib
# 51e6992e), and (3) the set of differing constants EQUALS the reviewed list expected_diffs.tsv (sets, not sizes).
# Writes $EXPORT_DIFF_OUT/VERDICT.txt (default out/). Needs both packages built (lake build HeckeBridge; lake build LeanClassics.Hecke.Bridge).
set -u
D=$(cd "$(dirname "$0")" && pwd); O=${EXPORT_DIFF_OUT:-$D/out}; mkdir -p "$O"; V=$O/VERDICT.txt; ok=1
bash "$D/plant.sh" > "$O/plant.log" 2>&1; prc=$?
grep -qx "RED AS PLANTED" "$O/plant.log" && [ $prc -eq 0 ] || { echo "FAIL plant.sh did not report RED AS PLANTED (rc=$prc)"; ok=0; }
bash "$D/run_all.sh" erase-inst > "$O/run_all.log" 2>&1; rrc=$?
[ $rrc -le 1 ] || { echo "FAIL run_all.sh rc=$rrc"; cat "$O/run_all.log"; ok=0; }
C=$O/cmp_erase-inst.txt
grep -q '^SUMMARY .*rootsEqualSet=True' "$C" || { echo "FAIL root sets differ"; ok=0; }
badroot=$(awk -F'\t' '$1!="SUMMARY" && $3=="root" && $2 !~ /\._proof_[0-9]+$/' "$C")
[ -z "$badroot" ] || { echo "FAIL definitions/statements differ:"; echo "$badroot"; ok=0; }
obs=$(grep -v '^SUMMARY' "$C" | cut -f1,2 | LC_ALL=C sort)
exp=$(grep -v '^#' "$D/expected_diffs.tsv" | cut -f1,2 | LC_ALL=C sort)
if [ "$obs" != "$exp" ]; then echo "FAIL observed diffs != expected_diffs.tsv:"; LC_ALL=C comm -3 <(echo "$exp") <(echo "$obs"); ok=0; fi
{
  [ $ok -eq 1 ] && echo "PASS: Hecke export diff, every OpenAI definition and bridge statement identical across the two Mathlib pins; $(echo "$obs" | grep -c .) reviewed Mathlib-side differences" \
                || echo "FAIL: Hecke export diff"
  tail -1 "$C"; grep -E '^(C0|base|M[123]|K|RED|CONTROL)' "$O/plant.log"
  echo "lean_classics HEAD $(git -C "$D" rev-parse HEAD)"
  sha256sum "$D"/Dump.lean.in "$D"/compare.py "$D"/mk.sh "$D"/run_all.sh "$D"/plant.sh "$D"/expected_diffs.tsv \
    "$D"/../HeckeBridge/Defs.lean "$D"/../HeckeBridge/Bridge.lean "$D"/../vendor/HeckeSevenEighths.lean \
    "$D"/../../lean_classics/LeanClassics/Hecke/{Shim,Defs,Bridge}.lean "$O"/hb_erase-inst.tsv "$O"/lc_erase-inst.tsv \
    | sed "s|$D/||"
} > "$V"
cat "$V"; [ $ok -eq 1 ]
