#!/usr/bin/env bash
# Planted control for the certificate: controls/CertPlant.lean (written by scripts/plants.py) proves, for eight
# mutated certificates P1-P8, that the certificate's own decision procedure REJECTS them: each line is
# `example : ¬ check(plant) := by decide +kernel`. Green means: lean exits 0, no error or sorry anywhere, and
# the set of lines holding `example : ¬` equals controls/certplant_lines.txt (a set comparison).
# (Stating the plants positively and expecting errors does not work: for Rat-valued checks the elaborator reports
# "reduction got stuck", which cannot be told apart from a check that cannot evaluate.)
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/CertPlant.lean > controls/plant.out 2>&1
rc=$?
python3 - "$rc" <<'PY'
import re, sys
rc = int(sys.argv[1])
out = open("controls/plant.out", encoding="utf-8").read()
src = open("controls/CertPlant.lean", encoding="utf-8").read().split("\n")
want = set(map(int, open("controls/certplant_lines.txt").read().split()))
got = {i + 1 for i, l in enumerate(src) if l.startswith("example : ¬ ")}
errs = re.findall(r"^controls/CertPlant\.lean:(\d+):\d+: error", out, re.M)
bad = "sorry" in out or "sorry" in "\n".join(src)
print(f"rc={rc} negation-lines={sorted(got)} want={sorted(want)} errors={errs} sorry={bad}")
if rc == 0 and not errs and not bad and got == want:
    print("PLANTS REJECTED AS PLANTED"); sys.exit(0)
print("CONTROL BROKEN"); sys.exit(1)
PY
