#!/usr/bin/env python3
"""Independent cross-check of the x = 3, N = 20 entry box (rung X3-2), not a proof.

The Lean box (`ClosedX3Box.hbox_x3`) is about the CLOSED FORM `Bclosed3` of `EntryClosedX3`. This script computes the
same matrix a different way, from the DEFINITION of the Weil quadratic form: problems/connes_approximants/weil_matrix.py
`WeilData(3, 20)` (Arb balls, 256 bits; archimedean part by Arb numerical integration, prime part summed over prime
powers p^k <= 3), moved to cosine coordinates exactly as controls/gen_x2n20.py does at x = 2 (B = S^-1 Ae S^-1,
S = diag(1/2, -1, 1, ...)). It reads M3, S3, D3 from the generated ConnesCvS/EntryBoxX3Data.lean, pairs entries on the
key (i, j) carried in the data, asserts the key sets are equal, and requires |B_ij - M3_ij / 2^S3| <= 2^D3/2^S3 + rad_ij
for every entry. It prints the largest deviation in units of the box radius.

CONTROL (always run): the same comparison against WeilData(3, 20) with the prime term removed (primes_override = [])
MUST fail, on the set of entries where the prime term exceeds the tolerance; the script prints that set's size and
requires it to be non-empty. Run from the package root. Needs python-flint, mpmath.
"""
import pathlib, re, sys
from fractions import Fraction as Fr
root = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(root.parent / "connes_approximants"))
import flint  # noqa: E402
flint.ctx.prec = 256
from weil_matrix import WeilData  # noqa: E402
import certify  # noqa: E402
from certify_lib import arb_to_frac  # noqa: E402

txt = (root / "ConnesCvS" / "EntryBoxX3Data.lean").read_text()
S3 = int(re.search(r"^def S3 : ℕ := (\d+)$", txt, re.M).group(1))
D3 = int(re.search(r"^def D3 : ℕ := (\d+)$", txt, re.M).group(1))
body = re.search(r"def M3 : List \(List ℤ\) :=\s*\[(.*)\]\s*\nend", txt, re.S).group(1)
rows = re.findall(r"\[([^\[\]]*)\]", body)
M3 = {(i, j): int(v) for i, r in enumerate(rows) for j, v in enumerate(r.split(","))}
X, N = 3, 20
n = N + 1
s = [Fr(1, 2)] + [Fr((-1) ** j) for j in range(1, n)]
rad_box = Fr(2 ** D3, 2 ** S3)


def bmatrix(W):
    Ae, _, _, _ = certify.blocks(W)
    out = {}
    for i in range(n):
        for j in range(n):
            mid, rad = arb_to_frac(Ae[i][j])
            out[(i, j)] = (mid / (s[i] * s[j]), rad / abs(s[i] * s[j]))
    return out


def compare(B):
    assert set(B) == set(M3), "key sets differ"
    bad, worst = [], Fr(0)
    for k in sorted(B):
        mid, rad = B[k]
        d = abs(mid - Fr(M3[k], 2 ** S3))
        worst = max(worst, d / rad_box)
        if d > rad_box + rad:
            bad.append(k)
    return bad, worst


B = bmatrix(WeilData(X, N))
bad, worst = compare(B)
maxrad = max(r for _, r in B.values())
print(f"x = 3, N = 20: {len(B)} entries paired on (i, j); box radius 2^{D3}/2^{S3} = {float(rad_box):.3e} (absolute); "
      f"largest Arb radius {float(maxrad):.3e} (absolute)")
print(f"largest |B_ij - M3_ij/2^S3| = {float(worst):.4f} box radii; outside: {len(bad)} {bad[:5]}")
Bc = bmatrix(WeilData(X, N, primes_override=[]))
badc, worstc = compare(Bc)
print(f"CONTROL (prime term removed): outside {len(badc)} of {len(Bc)}; largest deviation {float(worstc):.3e} box radii")
ok = not bad and len(badc) > 0
print("ENTRYBOX X3 XCHECK:", "PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
