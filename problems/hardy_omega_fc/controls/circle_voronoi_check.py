#!/usr/bin/env python3
"""Numeric control for rung C5 (smoothed Voronoi expansion, HardyC5).

(a) C5a: int phi_d(u) cos(a u + b) du = exp(-d^2 a^2/(4 pi)) cos b   (HardyC5.integral_phi_cos).
    Plant: 2 pi in place of 4 pi; must disagree.
(b) C5b: for k != 0 with l = |k|,
      What(k) = int_{rho>0} phi_d(rho - R) rho^2 I(rho l) d rho,   I(t) = J1(2 pi t)/t,
      D(k)    = What(k) - sqrt(R)/pi * l^{-3/2} exp(-pi d^2 l^2) cos(2 pi R l - 3 pi/4),
    and HardyC5.abs_What_sub_le claims |D(k)| <= 130 l^{-5/2} (R >= 2, 0 < d <= 1).
    We report max |D| l^{5/2} over the tested l. Plant: phase +3pi/4 in the main term; its max over all cases
    must exceed 10x the true max over all cases (the main term is really matched, not just absorbed by the constant 130).
(c) C5c, k = 0: |What(0) - pi int phi_d(u)(R+u)^2| <= 4 (HardyC5.What_zero_sub) -- here it is ~e^{-pi R^2/d^2}.
Exit 0 iff all true checks hold and both plants are detected.
"""
import sys
from mpmath import mp, mpf, exp, pi, sqrt, cos, besselj, quad, inf, fabs

mp.dps = 30


def phi(d, u):
    return exp(-pi * u * u / (d * d)) / d


def gauss_lhs(d, a, b):
    return quad(lambda u: phi(d, u) * cos(a * u + b), [-inf, 0, inf])


def I(t):
    return pi if t == 0 else besselj(1, 2 * pi * t) / t


def What(R, d, l):
    lo, hi = max(mpf(0), R - 12 * d), R + 12 * d
    pts = [lo + (hi - lo) * j / 64 for j in range(65)]
    return quad(lambda r: phi(d, r - R) * r * r * I(r * l), pts)


def main():
    ok = True
    # (a)
    worst, plant_min = mpf(0), mpf(1)
    for d in (mpf(1) / 2, mpf(1), mpf(3) / 10):
        for a in (mpf(1), 2 * pi, mpf(7)):
            for b in (mpf(0), mpf(1) / 3, -3 * pi / 4):
                lhs = gauss_lhs(d, a, b)
                rhs = exp(-d * d * a * a / (4 * pi)) * cos(b)
                bad = exp(-d * d * a * a / (2 * pi)) * cos(b)
                worst = max(worst, fabs(lhs - rhs))
                if fabs(cos(b)) > mpf("0.1"):
                    plant_min = min(plant_min, fabs(lhs - bad))
    print(f"(a) gauss: max |lhs-rhs| = {float(worst):.3e}; planted 2pi min |lhs-bad| = {float(plant_min):.3e}")
    ok &= worst < mpf("1e-20") and plant_min > mpf("1e-4")
    # (b)
    ls = [sqrt(n) for n in (1, 2, 4, 5, 8, 9, 10, 13, 25, 50, 100)]
    T, Pm = mpf(0), mpf(0)
    for R, d in ((mpf(10), mpf(1) / 2), (mpf(10), mpf(1)), (mpf(30), mpf(1) / 3)):
        tmax, pmax = mpf(0), mpf(0)
        for l in ls:
            W = What(R, d, l)
            m = sqrt(R) / pi * l ** (-mpf(3) / 2) * exp(-pi * d * d * l * l)
            Dt = W - m * cos(2 * pi * R * l - 3 * pi / 4)
            Dp = W - m * cos(2 * pi * R * l + 3 * pi / 4)
            tmax = max(tmax, fabs(Dt) * l ** (mpf(5) / 2))
            pmax = max(pmax, fabs(Dp) * l ** (mpf(5) / 2))
        print(f"(b) R={float(R)} d={float(d)}: max |D| l^(5/2) = {float(tmax):.4f} (bound 130); planted phase: {float(pmax):.4f}")
        ok &= tmax <= 130
        T, Pm = max(T, tmax), max(Pm, pmax)
    print(f"(b) over all cases: true max {float(T):.4f}, planted max {float(Pm):.4f} (must exceed 10x true)")
    ok &= Pm > 10 * T
    # (c)
    for R, d in ((mpf(2), mpf(1)), (mpf(10), mpf(1) / 2)):
        W0 = quad(lambda u: phi(d, u) * (pi * (R + u) ** 2 if R + u > 0 else 0), [-inf, -R, 0, inf])
        P = pi * quad(lambda u: phi(d, u) * (R + u) ** 2, [-inf, -R, 0, inf])
        print(f"(c) R={float(R)} d={float(d)}: |What(0) - P| = {float(fabs(W0 - P)):.3e} (bound 4)")
        ok &= fabs(W0 - P) <= 4
    print("PASS" if ok else "FAIL")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
