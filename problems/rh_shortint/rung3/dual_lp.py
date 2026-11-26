"""Float model (NOT a certificate) of an upper bound for CMS's C+(A).

Weak duality: if G^ in L^1 is even and real, G^ = 1 on [-1,1] and 1-A <= G^(t) <= 1 for |t| > 1, then for every
even real F in L^1:  F(0) - A int_{|t|>1} F^_+ = int F^ - A int_{|t|>1} F^_+ <= int F^ G^ = int F G <= ||G||_inf ||F||_1
(Fubini; for |t|>1, F^(1-G^) <= A F^_+ because 0 <= 1-G^ <= A). Hence C+(A) <= ||G||_inf.
Model: G^ piecewise linear, knots j*h, G^(t)=1 for t<=1, values v_j in [1-A, 1] on (1, T), G^(T)=0.
Minimise max |G(x)| sampled on [0, X].  Usage: python3 -I dual_lp.py A h T X nx [out.json]
"""
import sys
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, hstack, vstack


def solve(A, h, T, X, nx):
    N = int(round(T / h))
    j1 = int(round(1 / h))
    x = (np.arange(nx) + 0.5) * X / nx
    s = np.sinc(x * h) ** 2
    base = h * s + sum(2 * h * np.cos(2 * np.pi * j * h * x) * s for j in range(1, j1 + 1))  # G^=1 on knots <= 1
    free = list(range(j1 + 1, N))
    Bm = np.stack([2 * h * np.cos(2 * np.pi * j * h * x) * s for j in free], axis=1)
    nv = len(free) + 1  # v's and m
    c = np.zeros(nv); c[-1] = 1
    ones = np.ones((nx, 1))
    Aub = vstack([hstack([csr_matrix(Bm), csr_matrix(-ones)]), hstack([csr_matrix(-Bm), csr_matrix(-ones)])])
    bub = np.concatenate([-base, base])
    bounds = [(1 - A, 1)] * len(free) + [(0, None)]
    r = linprog(c, A_ub=Aub, b_ub=bub, bounds=bounds, method='highs')
    assert r.status == 0, r.message
    return r.x[-1], r.x[:-1]


if __name__ == '__main__':
    A = float(Fraction(sys.argv[1])); h = float(Fraction(sys.argv[2])); T = float(sys.argv[3])
    X = float(sys.argv[4]); nx = int(sys.argv[5])
    m, v = solve(A, h, T, X, nx)
    print(f"A={sys.argv[1]} h={sys.argv[2]} T={T} X={X} nx={nx}: sampled max|G| = {m:.6f}  (C+(A) <~ this)")
    if len(sys.argv) > 6:
        import json
        Aq = Fraction(sys.argv[1]); lo = 1 - Aq
        vq = [min(max(Fraction(round(t * 10**9), 10**9), lo), Fraction(1)) for t in v]
        N = int(round(T / h)); j1 = int(round(1 / h))
        json.dump(dict(A=str(Aq), h=sys.argv[2], v=[str(t) for t in [Fraction(1)] * (j1 + 1) + vq],
                       m_float=m, note='G^ knots j*h, j<N, G^(N h)=0; float LP, not certified'),
                  open(sys.argv[6], 'w'), indent=1)
