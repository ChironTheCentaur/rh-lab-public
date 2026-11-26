"""Float search (NOT a certificate) for the dual of CMS's C+(A), with cutting planes: solve the LP on a grid,
find the true local maxima of |G| on a fine grid, add them as constraints, repeat. Certificate: cert_dual.py.
Usage: python3 -I dual_lp2.py A h T X nx rounds out.json
"""
import json, sys
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, hstack, vstack


def cols(x, h, j1, N):
    s = np.sinc(x * h) ** 2
    base = h * s + sum(2 * h * np.cos(2 * np.pi * j * h * x) * s for j in range(1, j1 + 1))
    Bm = np.stack([2 * h * np.cos(2 * np.pi * j * h * x) * s for j in range(j1 + 1, N)], axis=1)
    return base, Bm


def lp(x, A, h, j1, N):
    base, Bm = cols(x, h, j1, N)
    nf = N - j1 - 1
    one = np.ones((len(x), 1))
    Aub = vstack([hstack([csr_matrix(Bm), csr_matrix(-one)]), hstack([csr_matrix(-Bm), csr_matrix(-one)])])
    bub = np.concatenate([-base, base])
    c = np.zeros(nf + 1); c[-1] = 1
    r = linprog(c, A_ub=Aub, b_ub=bub, bounds=[(1 - A, 1)] * nf + [(0, None)], method='highs')
    assert r.status == 0, r.message
    return r.x[-1], r.x[:-1]


def Gfun(x, v, h, j1, N):
    base, Bm = cols(x, h, j1, N)
    return base + Bm @ v


def peaks(v, h, j1, N, X, dx=0.002, top=4000):
    pts = []
    for a in np.arange(0, X, 20.0):
        x = np.arange(a, min(a + 20.0, X), dx)
        g = np.abs(Gfun(x, v, h, j1, N))
        i = np.where((g[1:-1] >= g[:-2]) & (g[1:-1] >= g[2:]))[0] + 1
        pts += list(zip(g[i], x[i]))
    pts.sort(reverse=True)
    return np.array([p[1] for p in pts[:top]]), (pts[0][0] if pts else 0.0)


if __name__ == '__main__':
    Aq = Fraction(sys.argv[1]); hq = Fraction(sys.argv[2])
    A, h = float(Aq), float(hq); T = float(sys.argv[3]); X = float(sys.argv[4]); nx = int(sys.argv[5])
    rounds = int(sys.argv[6]); out = sys.argv[7]
    N = int(round(T / h)); j1 = int(round(1 / h))
    x = (np.arange(nx) + 0.5) * X / nx
    for r in range(rounds):
        m, v = lp(x, A, h, j1, N)
        px, true = peaks(v, h, j1, N, X)
        print(f"round {r}: LP max {m:.6f}, true max on [0,X] {true:.6f}, points {len(x)}", flush=True)
        x = np.unique(np.concatenate([x, px]))
    vq = [min(max(Fraction(round(t * 10**9), 10**9), 1 - Aq), Fraction(1)) for t in v]
    json.dump(dict(A=str(Aq), h=str(hq), v=[str(t) for t in [Fraction(1)] * (j1 + 1) + vq], m_float=true,
                   note='G^ knots j*h, G^(N h)=0; float search, not certified'), open(out, 'w'), indent=1)
