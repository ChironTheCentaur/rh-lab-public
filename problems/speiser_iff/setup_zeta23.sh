#!/usr/bin/env bash
# Builds vendor/zeta23: the Mathlib v4.35.0 port of zeta23 committed in problems/zeta23_v435/zeta23 (upstream
# e1a4e650 + scripted port, lean-batch PASS 8d7975e6, #292), with its three verbatim copies of PNT+ files
# (Sobolev, Fourier, ZetaConj) replaced by imports of the PNT+ originals, so that zeta23 and PNT+ can share one
# environment (the copies redeclare the same 191 names). Content check: the copies must equal PNT+'s files
# modulo imports, whitespace and blueprint annotations; this script refuses to patch otherwise.
#
# 2026-11-05: moved from a clone of upstream e1a4e650 (Mathlib 51e6992e) to a copy of the ported tree, together
# with problems/speiser moving to PNT+ 127b50e3 (Mathlib 56a00585 = v4.35.0). One known proof-only difference is
# allowed, by exact text and exact count: the zeta23 port of Fourier.nnnorm_eq_of_mem_circle closes its `simp` with
# `simp [Circle.norm_coe]` where PNT+ 127b50e3 has `simp`. The statement is identical; anything else refuses.
set -euo pipefail
cd "$(dirname "$0")"
SRC=../zeta23_v435/zeta23
[ -f "$SRC/lakefile.toml" ] || { echo "REFUSED: $SRC missing"; exit 1; }
rm -rf vendor/zeta23
mkdir -p vendor/zeta23/zeta23
# the source tree only: never its build outputs
tar -C "$SRC" --exclude=./.lake -cf - . | tar -C vendor/zeta23/zeta23 -xf -
PNT=../speiser/.lake/packages/PrimeNumberTheoremAnd/PrimeNumberTheoremAnd
[ -d "$PNT" ] || PNT=.lake/packages/PrimeNumberTheoremAnd/PrimeNumberTheoremAnd
[ -d "$PNT" ] || { echo "REFUSED: no PNT+ checkout (run lake env true in ../speiser first)"; exit 1; }
python3 - "$PNT" <<'PY'
import re, sys, pathlib
pnt = pathlib.Path(sys.argv[1]); z = pathlib.Path("vendor/zeta23/zeta23/Zeta23/FromPNTPlus")
# (file, text in the zeta23 copy, text in PNT+, required count): proof-only differences, nothing else
ALLOWED = [("Fourier", "(by simp [Circle.norm_coe])", "(by simp)", 1)]
def norm(t):
    t = re.sub(r"/-[\s\S]*?-/", "", t)                       # comments, docstrings, blueprint text
    t = re.sub(r"@\[blueprint[\s\S]*?\)\]", "", t)
    t = "\n".join(l for l in t.splitlines() if not l.startswith("import ") and not l.startswith("blueprint_comment"))
    return re.sub(r"\s+", " ", t).strip()
for f in ["Sobolev", "Fourier", "ZetaConj"]:
    a, b = norm((z / f"{f}.lean").read_text()), norm((pnt / f"{f}.lean").read_text())
    for g, ours, theirs, n in ALLOWED:
        if g == f:
            if a.count(ours) != n or b.count(theirs) < n:
                sys.exit(f"REFUSED: {f}.lean allowed difference {ours!r} -> {theirs!r} not found {n} time(s)")
            a = a.replace(ours, theirs)
    if a != b:
        sys.exit(f"REFUSED: zeta23 copy {f}.lean differs from PNT+ in content")
    (z / f"{f}.lean").write_text(f"-- Patched by setup_zeta23.sh: verbatim copy replaced by the PNT+ original.\nimport PrimeNumberTheoremAnd.{f}\n")
    print(f"patched {f}.lean (content equal to PNT+ modulo imports/comments/whitespace and the listed proof-only difference)")
PY
