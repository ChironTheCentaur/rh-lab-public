#!/usr/bin/env python3
"""Sanity check, not a proof: R_s(c_n) summed directly in mpmath (20,000 terms plus the trapezoid tail, 25 digits)
must lie in the enclosures E{s}_n of the generated ConnesCvS/EntryFreqVals{1,2,3}.lean. The endpoints are read from
those files. Needs mpmath. Run from the package root. PLANT=1 shifts E3_20 up by three of its widths before the
comparison: the check must then report 62 of 63."""
import os, re, pathlib
from fractions import Fraction as F
import mpmath as mp
root = pathlib.Path(__file__).resolve().parent.parent
mp.mp.dps = 25
L = mp.log(2)
J = 20000
bad, seen = [], set()
for s in (1, 2, 3):
    txt = (root / "ConnesCvS" / f"EntryFreqVals{s}.lean").read_text()
    for m in re.finditer(rf"def E{s}_(\d+) : IntervalRat := mkI \((-?\d+)(?: / (\d+))? : ℚ\) \((-?\d+)(?: / (\d+))? : ℚ\)", txt):
        n = int(m.group(1)); seen.add((s, n))
        lo = F(int(m.group(2)), int(m.group(3) or 1)); hi = F(int(m.group(4)), int(m.group(5) or 1))
        if os.environ.get("PLANT") == "1" and (s, n) == (3, 20):
            lo, hi = lo + 3 * (hi - lo), hi + 3 * (hi - lo)
        c = 2 * mp.pi * n / L
        b = lambda j: 2 * j + mp.mpf(5) / 2
        if s == 1:
            f = lambda j: 1 / (2 * (j + 1)) - b(j) / (b(j) ** 2 + c ** 2)
            T = mp.log(b(J) ** 2 + c ** 2) / 4 - mp.log(b(J) - mp.mpf(1) / 2) / 2
        elif s == 2:
            f = lambda j: c / (b(j) ** 2 + c ** 2); T = mp.atan(c / b(J)) / 2
        else:
            f = lambda j: (b(j) ** 2 - c ** 2) / (b(j) ** 2 + c ** 2) ** 2; T = b(J) / (b(J) ** 2 + c ** 2) / 2
        v = mp.fsum(f(j) for j in range(J)) + T + f(J) / 2
        tol = mp.mpf(10) ** -12  # tail error of the trapezoid rule at J = 20000 is below this for c <= 200 (L3b bounds)
        if not (mp.mpf(lo.numerator) / lo.denominator - tol <= v <= mp.mpf(hi.numerator) / hi.denominator + tol):
            bad.append((s, n, mp.nstr(v, 15), float(lo), float(hi)))
want = {(s, n) for s in (1, 2, 3) for n in range(21)}
assert seen == want, sorted(want ^ seen)
print("outside:", bad)
print(f"ENTRY FREQ XCHECK: {len(want) - len(bad)} of {len(want)} inside")
