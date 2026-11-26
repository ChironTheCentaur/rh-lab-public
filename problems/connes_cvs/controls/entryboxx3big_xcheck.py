#!/usr/bin/env python3
"""Independent cross-check of the XL-3 boxes (a_n, b_n of Connes's x = 3 matrix, 1 <= n <= 100), not a proof.

The Lean boxes (`EntryBoxX3Big.aW3_box`, `bW3_box`) are about `aW3`, `bW3` read off the CLOSED FORM `Bclosed3`. This script
computes a_n, b_n a different way, from the DEFINITION of the Weil quadratic form: problems/connes_approximants/
weil_matrix.py `WeilData(3, 100)` (Arb balls, 256 bits; archimedean part by Arb numerical integration, prime part summed
over prime powers p^k <= 3). It reads bM, aM, SB, DB, DA from the generated ConnesCvS/EntryBoxX3BigData.lean, pairs on the
key n carried in the data (list index n - 1), asserts the key sets are equal, and requires
|W.a[n] - aM_n/2^SB| <= 2^DA/2^SB + rad and |W.b[n] - bM_n/2^SB| <= 2^DB/2^SB + rad for every n.

CONTROL (always run): the same comparison against WeilData(3, 100) with the prime term removed (primes_override = [])
MUST fail on a non-empty set of n. The Arb radii must be below 1/100 of the box radius (else the tolerance is loose). Run from the package root. Needs python-flint, mpmath.
"""
import pathlib, re, sys
from fractions import Fraction as Fr
root = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(root.parent / "connes_approximants"))
import flint  # noqa: E402
flint.ctx.prec = 256
from weil_matrix import WeilData  # noqa: E402
from certify_lib import arb_to_frac  # noqa: E402

txt = (root / "ConnesCvS" / "EntryBoxX3BigData.lean").read_text()
num = lambda name: int(re.search(rf"^def {name} : ℕ := (\d+)$", txt, re.M).group(1))
SB, DB, DA = num("SB"), num("DB"), num("DA")
lst = lambda name: [int(v) for v in re.search(rf"def {name} : List ℤ :=\s*\[([^\]]*)\]", txt).group(1).split(",")]
bM = {n + 1: v for n, v in enumerate(lst("bM"))}
aM = {n + 1: v for n, v in enumerate(lst("aM"))}
X, N = 3, 100
radb, rada = Fr(2 ** DB, 2 ** SB), Fr(2 ** DA, 2 ** SB)


def compare(W):
    keys = set(range(1, N + 1))
    assert set(bM) == keys and set(aM) == keys, "key sets differ"
    bad, worst, maxrad = [], Fr(0), Fr(0)
    for n in sorted(keys):
        for name, M, r, v in (("b", bM, radb, W.b[n]), ("a", aM, rada, W.a[n])):
            mid, rad = arb_to_frac(v)
            d = abs(mid - Fr(M[n], 2 ** SB))
            maxrad = max(maxrad, rad / r)
            worst = max(worst, d / r)
            if d > r + rad:
                bad.append((name, n))
    return bad, worst, maxrad


bad, worst, maxrad = compare(WeilData(X, N))
print(f"x = 3, n = 1..{N}: a and b paired on n; box radii b 2^{DB}/2^{SB} = {float(radb):.3e}, a 2^{DA}/2^{SB} = "
      f"{float(rada):.3e} (absolute)")
print(f"largest deviation = {float(worst):.4f} box radii; largest Arb radius {float(maxrad):.3e} box radii; outside: {len(bad)} {bad[:5]}")
badc, worstc, _ = compare(WeilData(X, N, primes_override=[]))
print(f"CONTROL (prime term removed): outside {len(badc)} of {2 * N}; largest deviation {float(worstc):.3e} box radii")
ok = not bad and len(badc) > 0 and maxrad < Fr(1, 100)
print("ENTRYBOXX3BIG XCHECK:", "PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
