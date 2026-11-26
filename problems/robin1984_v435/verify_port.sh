#!/usr/bin/env bash
# Rebuild problems/robin1984_v435 from its inputs and compare byte for byte with the committed copy.
#   ROBIN_GIT=<clone of kimihiro64/Robin1984> PNT_GIT=<clone holding kimihiro64/PrimeNumberTheoremAnd f8f58c74 AND
#   upstream AlexKontorovich/PrimeNumberTheoremAnd 127b50e3> bash problems/robin1984_v435/verify_port.sh [--plant]
# Steps: make_copy.py (closure of nicolas_rh + robin_finite imports, PNT+ rebased onto upstream), then fix_v435.py.
# Files written by hand (EXTRA below) are left out of the comparison and listed. --plant appends one byte to a copy of
# a committed source file and requires the comparison to FAIL. Prints VERIFY_PORT: PASS|FAIL; exit 0 iff PASS (or,
# with --plant, iff the plant was caught).
set -u
HERE=$(cd "$(dirname "$0")" && pwd)
ROBIN_GIT=${ROBIN_GIT:?set ROBIN_GIT to a clone of kimihiro64/Robin1984}
PNT_GIT=${PNT_GIT:?set PNT_GIT to a PrimeNumberTheoremAnd clone with the fork and upstream commits}
EXTRA='lakefile.toml lake-manifest.json lean-toolchain make_copy.py fix_v435.py verify_port.sh README.md AxiomAudit.lean PlantedSorry.lean Census.lean verdicts controls pnt/lakefile.toml pnt/lake-manifest.json pnt/lean-toolchain'
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
python3 -I "$HERE/make_copy.py" "$ROBIN_GIT" "$PNT_GIT" "$T/new" > "$T/copy.out" 2>&1 || { tail -5 "$T/copy.out"; echo "VERIFY_PORT: FAIL (make_copy)"; exit 1; }
python3 -I "$HERE/fix_v435.py" "$T/new" > "$T/fix.out" 2>&1 || { cat "$T/fix.out"; echo "VERIFY_PORT: FAIL (fix_v435)"; exit 1; }
tail -1 "$T/fix.out"
mkdir "$T/committed"; (cd "$HERE" && tar --exclude=.lake -cf - .) | tar -x -C "$T/committed"
for x in $EXTRA; do [ -e "$T/committed/$x" ] && { echo "extra (not compared): $x"; rm -rf "$T/committed/$x"; }; done
if [ "${1:-}" = --plant ]; then
  f=pnt/PrimeNumberTheoremAnd/MediumPNT.lean; printf 'x' >> "$T/committed/$f"; echo "PLANT: appended one byte to $f"
fi
if diff -r -q "$T/new" "$T/committed" > "$T/diff.out"; then
  echo "files compared: $(find "$T/new" -type f | wc -l)"; echo "VERIFY_PORT: PASS"; r=0
else
  head -20 "$T/diff.out"; echo "VERIFY_PORT: FAIL ($(wc -l < "$T/diff.out") differences)"; r=1
fi
if [ "${1:-}" = --plant ]; then [ $r = 1 ] && { echo "PLANT CAUGHT"; exit 0; } || { echo "PLANT MISSED"; exit 1; }; fi
exit $r
