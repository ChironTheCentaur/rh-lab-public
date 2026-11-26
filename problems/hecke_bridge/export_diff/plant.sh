#!/usr/bin/env bash
# Planted controls for the export diff (Dump.lean.in + compare.py). Needs both packages built and run_all.sh's tools.
#  C0  lean_classics' Defs recompiled here as module HeckeBridge.Defs must dump IDENTICALLY to the shipped
#      LeanClassics.Hecke.Defs (the recompile path and the package-name normalisation change nothing).
#  M1-M3  the same recompile with one OpenAI definition mutated; against OpenAI's package, the set of differing
#      constants must grow by the mutated definition and otherwise only by auxiliary `._proof_N` obligations whose
#      statements mention the mutated value (sets compared, not sizes); nothing may vanish:
#      M1 parityPair's 3 * L ^ 2 -> 4 * L ^ 2, M2 LFunction's / 6 -> / 5, M3 xShift's 2 * a -> a.
#  K   compare.py on a copy of OpenAI's dump with one Mathlib dependency's hash flipped must report exactly that one.
# Prints RED AS PLANTED (exit 0) or CONTROL BROKEN (exit 1).
set -u
D=$(cd "$(dirname "$0")" && pwd); O=${EXPORT_DIFF_OUT:-$D/out}/plant; rm -rf "$O"; mkdir -p "$O"; M=erase-inst
export PATH="$HOME/.elan/bin:$PATH"
HB=$D/..; LC=$D/../../lean_classics; ok=1
dump() { # dump PKGDIR IMPORT MODS OUT [EXTRA_LEAN_PATH]
  "$D/mk.sh" "$2" "$3" "$4" $M "$4.lean"
  (cd "$1" && lake env bash -c "LEAN_PATH=${5:+$5:}\$LEAN_PATH lean '$4.lean'") > "$4.log" 2>&1 || { echo "dump $4 failed"; cat "$4.log"; ok=0; }
}
setof() { python3 "$D/compare.py" "$1" "$2" | grep -v '^SUMMARY' | cut -f2 | LC_ALL=C sort; }
dump "$HB" HeckeBridge.Defs '`HeckeBridge.Defs' "$O/hb_defs.tsv"
dump "$LC" LeanClassics.Hecke.Defs '`LeanClassics.Hecke.Defs' "$O/lc_defs.tsv"
mkvariant() { # mkvariant NAME SED -> compiled module HeckeBridge.Defs under $O/NAME
  local T=$O/$1; mkdir -p "$T/HeckeBridge"
  sed "$2" "$LC/LeanClassics/Hecke/Defs.lean" > "$T/HeckeBridge/Defs.lean"
  if [ -n "$2" ] && cmp -s "$T/HeckeBridge/Defs.lean" "$LC/LeanClassics/Hecke/Defs.lean"; then echo "$1: sed changed nothing"; ok=0; return 1; fi
  (cd "$LC" && lake env lean --root="$T" -o "$T/HeckeBridge/Defs.olean" "$T/HeckeBridge/Defs.lean") > "$T/build.log" 2>&1 \
    || { echo "$1: build failed"; tail -5 "$T/build.log"; ok=0; return 1; }
  dump "$LC" HeckeBridge.Defs '`HeckeBridge.Defs' "$O/$1.tsv" "$T"
}
mkvariant C0 '' && { python3 "$D/compare.py" "$O/lc_defs.tsv" "$O/C0.tsv" > "$O/C0.cmp"; r=$?; tail -1 "$O/C0.cmp"
  [ $r -eq 0 ] && echo "C0 identical to shipped: OK" || { echo "C0 differs from the shipped Defs"; ok=0; }; }
setof "$O/hb_defs.tsv" "$O/lc_defs.tsv" > "$O/base.set"
echo "base: $(wc -l < "$O/base.set") constants differ between the pins on Defs' closure"
for v in 'M1|s/(3 \* L ^ 2)$/(4 * L ^ 2)/|OAI.SevenEighths.EisensteinTheta.parityPair' \
         'M2|s/continuedLattice χ s \/ 6$/continuedLattice χ s \/ 5/|OAI.SevenEighths.HeckeFamily.LFunction' \
         'M3|s/(2 \* a - b - L \* e) \/ (2 \* L)/(a - b - L * e) \/ (2 * L)/|OAI.SevenEighths.EisensteinTheta.xShift'; do
  IFS='|' read -r name expr want <<< "$v"
  mkvariant "$name" "$expr" || continue
  setof "$O/hb_defs.tsv" "$O/$name.tsv" > "$O/$name.set"
  new=$(LC_ALL=C comm -13 "$O/base.set" "$O/$name.set" | tr '\n' ' '); gone=$(LC_ALL=C comm -23 "$O/base.set" "$O/$name.set" | tr '\n' ' ')
  echo "$name: new diffs [ ${new}] vanished [ ${gone}] want [ $want ]"
  # the mutated definition must appear; anything else new may only be an auxiliary proof obligation (`._proof_N`,
  # e.g. `0 < 4 * L ^ 2`) whose STATEMENT mentions the mutated value, and nothing may vanish
  extra=$(printf '%s\n' $new | grep -v '^$' | grep -vxF "$want" | grep -vE '\._proof_[0-9]+$' | tr '\n' ' ')
  case " $new" in *" $want "*) ;; *) echo "$name: $want NOT flagged"; ok=0;; esac
  [ -z "$extra" ] || { echo "$name: unexpected [ $extra]"; ok=0; }
  [ -z "$gone" ] || ok=0
done
# K: compare.py itself, one flipped Mathlib-dependency hash
dep=$(awk -F'\t' '$2=="dep" && $1=="Complex.exp" {print $1}' "$O/hb_defs.tsv")
[ "$dep" = Complex.exp ] || { echo "K: Complex.exp not in closure"; ok=0; }
awk -F'\t' 'BEGIN{OFS="\t"} $1=="Complex.exp" {$5=$5+1} {print}' "$O/hb_defs.tsv" > "$O/hb_flip.tsv"
k=$(setof "$O/hb_defs.tsv" "$O/hb_flip.tsv" | tr '\n' ' '); echo "K: [ $k] want [ Complex.exp ]"
[ "$k" = "Complex.exp " ] || ok=0
sha256sum "$D/Dump.lean.in" "$D/compare.py" "$D/mk.sh" "$LC/LeanClassics/Hecke/Defs.lean" "$HB/HeckeBridge/Defs.lean"
if [ $ok -eq 1 ]; then echo "RED AS PLANTED"; exit 0; else echo "CONTROL BROKEN"; exit 1; fi
