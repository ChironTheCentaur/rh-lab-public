#!/usr/bin/env bash
# Planted control for scripts/regen_check.sh: in a copy of this package, change one digit of a row's slope;
# regen_check must then FAIL naming that file.
set -u
cd "$(dirname "$0")/.."
T=$(mktemp -d)
tar --exclude=.lake -cf - . | (cd "$T" && tar xf -)
python3 - "$T/RobinFinite/Rows/Row010.lean" <<'PY'
import re, sys
p = sys.argv[1]; s = open(p).read()
m = re.search(r"lambda := \((\d+)", s); d = m.group(1)
new = d[:-1] + str((int(d[-1]) + 1) % 10)
open(p, "w").write(s[:m.start(1)] + new + s[m.end(1):])
PY
bash "$T/scripts/regen_check.sh" > "$T/regen.out" 2>&1
rc=$?
if [ "$rc" -ne 0 ] && grep -q "Row010.lean" "$T/regen.out" && ! grep -q "REGEN IDENTICAL" "$T/regen.out"; then
  echo "rc=$rc; RED AS PLANTED"; exit 0
fi
echo "rc=$rc; CONTROL BROKEN"; cat "$T/regen.out"; exit 1
