#!/usr/bin/env bash
# Planted control for controls/plant.sh: in a copy of this package, replace plant P5 (a mutated slope) with the
# REAL row000 slope, so its `¬ RobinLayerChecks ...` is false; plant.sh must then say CONTROL BROKEN.
set -u
cd "$(dirname "$0")/.."
T=$(mktemp -d)
tar --exclude=.lake -cf - . | (cd "$T" && tar xf -)
ln -s "$PWD/.lake" "$T/.lake"
python3 - "$T" <<'PY'
import re, sys
T = sys.argv[1]
lam = re.search(r"lambda := (\(\d+ / \d+\))", open(f"{T}/RobinFinite/Rows/Row000.lean").read()).group(1)
p = f"{T}/controls/CertPlant.lean"; src = open(p).read().split("\n")
i = [k for k, l in enumerate(src) if l.startswith("example : ¬ RobinLayerChecks")]
assert len(i) == 1
src[i[0]] = re.sub(r"\] \(\d+ / \d+\) :=", "] " + lam + " :=", src[i[0]])
open(p, "w").write("\n".join(src))
PY
bash "$T/controls/plant.sh" > "$T/p.out" 2>&1
rc=$?
cat "$T/p.out" | tail -2
if [ "$rc" -ne 0 ] && grep -q "CONTROL BROKEN" "$T/p.out"; then echo "RED AS PLANTED"; exit 0; fi
echo "PLANT.SH CANNOT FAIL"; exit 1
