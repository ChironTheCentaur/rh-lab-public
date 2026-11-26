"""Search (float) for a test function F for CMS's C+(A); NOT a certificate.

F^ is even and piecewise linear with knots t_j = j*h (0 <= j < N), F^(N*h) = 0, so
F(x) = sinc(h x)^2 * (h u_0 + 2h sum_{j>=1} u_j cos(2 pi j h x)).
J(F) = (F(0) - A * int_{|t|>1} F^(t)_+ dt) / ||F||_1.  ||F||_1 is sampled on [0, X] with X = n_per/h
(n_per alias periods, so the replicas at multiples of 1/h are seen). The certificate is cert.py.
Usage: python3 -I lp2.py A h T n_per nx out.json
"""
import json, sys
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, hstack, vstack, identity


def solve(A, h, T, n_per, nx):
    N = int(round(T / h))
    tj = np.arange(N) * h
    X = n_per / h
    x = (np.arange(nx) + 0.5) * X / nx
    dx = X / nx
    s = np.sinc(x * h) ** 2
    Bm = np.empty((nx, N))
    Bm[:, 0] = h * s
    for j in range(1, N):
        Bm[:, j] = 2 * h * np.cos(2 * np.pi * x * tj[j]) * s
    F0 = np.array([h] + [2 * h] * (N - 1))
    jout = [j for j in range(N) if j * h >= 1 - 1e-12]
    nv = N + nx + len(jout)
    c = np.zeros(nv)
    c[:N] = -F0
    for k, j in enumerate(jout):
        c[N + nx + k] = A * 2 * h * (0.5 if abs(j * h - 1) < 1e-12 else 1.0)
    Bs = csr_matrix(Bm)
    I = identity(nx, format='csr')
    Z = csr_matrix((nx, len(jout)))
    R = np.zeros((len(jout), nv))
    for k, j in enumerate(jout):
        R[k, j] = 1
        R[k, N + nx + k] = -1
    L = np.zeros((1, nv))
    L[0, N:N + nx] = 2 * dx
    Aub = vstack([hstack([Bs, -I, Z]), hstack([-Bs, -I, Z]), csr_matrix(R), csr_matrix(L)])
    bub = np.concatenate([np.zeros(2 * nx + len(jout)), [1]])
    bounds = [(None, None)] * N + [(0, None)] * (nx + len(jout))
    r = linprog(c, A_ub=Aub, b_ub=bub, bounds=bounds, method='highs')
    assert r.status == 0, r.message
    return -r.fun, r.x[:N]


if __name__ == '__main__':
    A = Fraction(sys.argv[1]); h = Fraction(sys.argv[2]); T = Fraction(sys.argv[3])
    n_per = int(sys.argv[4]); nx = int(sys.argv[5]); out = sys.argv[6]
    J, u = solve(float(A), float(h), float(T), n_per, nx)
    u = u / u[0]
    uq = [str(Fraction(round(v * 10**9), 10**9)) for v in u]
    json.dump(dict(A=str(A), h=str(h), N=len(uq), u=uq, J_float=J,
                   note='F^ hats at t_j=j*h with values u_j; float LP value, not certified'),
              open(out, 'w'), indent=1)
    print(f"A={A} h={h} T={T} n_per={n_per} nx={nx} J_float={J:.6f} 1/J={1/J:.6f}")
