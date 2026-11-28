#!/usr/bin/env python3
"""Numeric control for rung C2 (Poisson for the radially smoothed lattice count).

LHS  = int phi_d(u) N(R+u) du  = sum_{n in Z^2} Psi_d(R - |n|),  Psi_d(t) = int_{-inf}^t phi_d
RHS  = sum_{k in Z^2} What(k),  What(k) = int_{R+u>0} phi_d(u) (R+u)^2 I((R+u)|k|) du,
       I(t) = 2 int_{-1}^1 sqrt(1-y^2) cos(2 pi t y) dy = J1(2 pi t)/t  (I(0) = pi)
phi_d(u) = d^-1 exp(-pi u^2/d^2)   (HardyC1.phi).
Plant: phi with the wrong normalisation (d^-1 exp(-u^2/d^2)); the two sides must then disagree.
Exit 0 iff the true identity holds to 1e-12 relative AND the plant is detected.
"""
import sys
from mpmath import mp, mpf, exp, pi, sqrt, erfc, besselj, quad, inf, fabs

mp.dps = 20

def I(t):
    return pi if t == 0 else besselj(1, 2 * pi * t) / t

def sides(R, d, c):
    # c = exponent scale: phi(u) = d^-1 exp(-c u^2/d^2); c = pi is the true phi_d
    phi = lambda u: exp(-c * u * u / (d * d)) / d
    # Psi(t) = int_{-inf}^t phi = d^-1 * (d/2) sqrt(pi/c) erfc(-sqrt(c) t / d)
    Psi = lambda t: sqrt(pi / c) / 2 * erfc(-sqrt(c) * t / d)
    M = int(R + 12 * d) + 2
    lhs = mpf(0)
    for m in range(-M, M + 1):
        for n in range(-M, M + 1):
            lhs += Psi(R - sqrt(m * m + n * n))
    # RHS grouped by |k|^2
    K = int(6 / d)  # e^{-pi d^2 K^2} = e^{-113} at d=1/2: far below 1e-12
    mult = {}
    for a in range(-K, K + 1):
        for b in range(-K, K + 1):
            s = a * a + b * b
            if s <= K * K:
                mult[s] = mult.get(s, 0) + 1
    rhs = mpf(0)
    for s, mu in sorted(mult.items()):
        q = sqrt(s)
        f = lambda u: phi(u) * (R + u) ** 2 * I((R + u) * q)
        pts = [-R, -12 * d, -6 * d, -3 * d, 0, 3 * d, 6 * d, 12 * d, inf]
        rhs += mu * quad(f, pts, maxdegree=10)
    return lhs, rhs

def main():
    R, d = mpf(10), mpf('0.5')
    lhs, rhs = sides(R, d, pi)
    rel = fabs(lhs - rhs) / fabs(lhs)
    print(f"true phi : LHS={mp.nstr(lhs, 20)} RHS={mp.nstr(rhs, 20)} rel={mp.nstr(rel, 3)}")
    lhs2, rhs2 = sides(R, d, mpf(1))
    lhs3 = lhs2
    rel2 = fabs(lhs2 - rhs2) / fabs(lhs2)
    print(f"PLANT c=1: LHS={mp.nstr(lhs2, 20)} RHS={mp.nstr(rhs2, 20)} rel={mp.nstr(rel2, 3)}")
    ok = rel < mpf('1e-12')
    planted_red = rel2 > mpf('1e-6')
    # the plant above changes BOTH sides consistently (same phi), so it should still AGREE: Poisson holds
    # for any weight.  The discriminating plant is a mismatched normalisation between the sides:
    rel3 = fabs(lhs3 - rhs) / fabs(rhs)
    print(f"PLANT mismatched (LHS c=1, RHS c=pi): rel={mp.nstr(rel3, 3)}")
    planted_red = rel3 > mpf('1e-6')
    consistent = rel2 < mpf('1e-12')
    print("identity", "PASS" if ok else "FAIL", "| same-weight c=1", "PASS" if consistent else "FAIL",
          "| plant", "RED (detected)" if planted_red else "GREEN (NOT detected)")
    sys.exit(0 if (ok and consistent and planted_red) else 1)

if __name__ == "__main__":
    main()
