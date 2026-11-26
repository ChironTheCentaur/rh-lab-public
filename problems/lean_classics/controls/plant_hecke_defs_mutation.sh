#!/usr/bin/env bash
# Planted control: the bridge must depend on OpenAI's definitions as written. Bridge.lean is compiled on top of
#   (P) the pristine LeanClassics/Hecke/Defs.lean            -> must compile with no error;
#   (M1) Defs with yShift's scale 3 * L ^ 2 -> L ^ 2  -> must fail (wrong quadratic form);
#   (M2) Defs with LFunction's / 6 -> / 5             -> must fail (wrong normalisation);
#   (M3) Defs with xShift's 2 * a -> a                -> must fail (wrong residue classes).
# Each variant is Defs + Bridge (import line dropped) in one file. Also runs the byte-binding checker (hecke_shim_check.py) against
# a one-character mutation of Defs, which must FAIL, and against the pristine file, which must PASS.
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
T=$(mktemp -d)
mk() { sed "$1" LeanClassics/Hecke/Defs.lean > "$T/$2.lean"; grep -v '^import LeanClassics.Hecke.Defs$' LeanClassics/Hecke/Bridge.lean >> "$T/$2.lean"
       cmp -s LeanClassics/Hecke/Defs.lean <(sed "$1" LeanClassics/Hecke/Defs.lean) && echo "$2: sed changed nothing" && return 1; return 0; }
ok=1
cp LeanClassics/Hecke/Defs.lean "$T/P.lean"; grep -v '^import LeanClassics.Hecke.Defs$' LeanClassics/Hecke/Bridge.lean >> "$T/P.lean"
lake env lean "$T/P.lean" > "$T/P.out" 2>&1; rc=$?; ne=$(grep -c ': error' "$T/P.out")
echo "P rc=$rc errors=$ne"; [ "$rc" -eq 0 ] && [ "$ne" -eq 0 ] || ok=0
for v in 'M1|s/rectangularPair (xShift a b L e) (yShift b L e) (L ^ 2) (3 \* L ^ 2)/rectangularPair (xShift a b L e) (yShift b L e) (L ^ 2) (L ^ 2)/' \
         'M2|s/continuedLattice χ s \/ 6/continuedLattice χ s \/ 5/' \
         'M3|s/(2 \* a - b - L \* e) \/ (2 \* L)/(a - b - L * e) \/ (2 * L)/'; do
  name=${v%%|*}; expr=${v#*|}
  mk "$expr" "$name" || { ok=0; continue; }
  lake env lean "$T/$name.lean" > "$T/$name.out" 2>&1; rc=$?; ne=$(grep -c ': error' "$T/$name.out")
  echo "$name rc=$rc errors=$ne"; [ "$rc" -ne 0 ] && [ "$ne" -gt 0 ] || ok=0
done
sed 's/continuedLattice χ s \/ 6/continuedLattice χ s \/ 5/' LeanClassics/Hecke/Defs.lean > "$T/DefsMut.lean"
python3 scripts/hecke_shim_check.py "$T/DefsMut.lean" > "$T/chk_mut.out"; rcm=$?
python3 scripts/hecke_shim_check.py > "$T/chk.out"; rcp=$?
echo "defs_check mutated rc=$rcm ($(head -c 60 "$T/chk_mut.out")...) pristine rc=$rcp"
[ "$rcm" -ne 0 ] && [ "$rcp" -eq 0 ] || ok=0
cat "$T/chk.out"
rm -rf "$T"
if [ "$ok" -eq 1 ]; then echo "RED AS PLANTED"; exit 0; else echo "CONTROL BROKEN"; exit 1; fi
