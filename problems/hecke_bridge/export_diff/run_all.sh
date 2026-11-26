#!/usr/bin/env bash
# Dump the closure in both packages (MODE: erase | erase-inst | raw) and compare. Needs both packages built.
set -u
D=$(cd "$(dirname "$0")" && pwd); O=${EXPORT_DIFF_OUT:-$D/out}; M=${1:-erase-inst}; mkdir -p "$O"
export PATH="$HOME/.elan/bin:$PATH"
(cd "$D/.." && "$D/mk.sh" HeckeBridge.Bridge '`HeckeBridge.Defs, `HeckeBridge.Bridge' "$O/hb_$M.tsv" "$M" "$O/DumpHB.lean" \
   && lake env lean "$O/DumpHB.lean") || exit 2
(cd "$D/../../lean_classics" && "$D/mk.sh" LeanClassics.Hecke.Bridge '`LeanClassics.Hecke.Defs, `LeanClassics.Hecke.Bridge' \
   "$O/lc_$M.tsv" "$M" "$O/DumpLC.lean" && lake env lean "$O/DumpLC.lean") || exit 2
python3 "$D/compare.py" "$O/hb_$M.tsv" "$O/lc_$M.tsv" > "$O/cmp_$M.txt"; rc=$?
tail -1 "$O/cmp_$M.txt"; exit $rc
