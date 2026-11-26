# Own float model (NOT a certificate): lower bound for C+(A) of Carneiro-Milinovich-Soundararajan (1.3)
# via an LP over even F with F^ piecewise linear on [-T,T] (hat basis, spacing h).
# J = (F(0) - A * int_{|t|>1} F^_+) / ||F||_1 ; truncating |F| at X makes J slightly optimistic.
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, hstack, vstack, identity


def solve(A, T=2.0, h=0.05, X=40.0, nx=6000):
    tj = np.arange(0, T + 1e-12, h)
    N = len(tj) - 1  # F^(tj[N]) = 0
    x = (np.arange(nx) + 0.5) * X / nx
    dx = X / nx
    s = np.sinc(x * h) ** 2
    Bm = np.empty((nx, N))
    Bm[:, 0] = h * s
    for j in range(1, N):
        Bm[:, j] = 2 * h * np.cos(2 * np.pi * x * tj[j]) * s
    F0 = np.array([h] + [2 * h] * (N - 1))
    out = [j for j in range(N) if tj[j] > 1 - 1e-12]
    nv = N + nx + len(out)
    c = np.zeros(nv)
    c[:N] = -F0
    for k, j in enumerate(out):
        c[N + nx + k] = A * 2 * h * (0.5 if abs(tj[j] - 1) < 1e-12 else 1.0)
    Bs = csr_matrix(Bm)
    I = identity(nx, format='csr')
    Z = csr_matrix((nx, len(out)))
    Aub = vstack([hstack([Bs, -I, Z]), hstack([-Bs, -I, Z])])
    R = np.zeros((len(out), nv))
    for k, j in enumerate(out):
        R[k, j] = 1
        R[k, N + nx + k] = -1
    L = np.zeros((1, nv))
    L[0, N:N + nx] = 2 * dx
    Aub = vstack([Aub, csr_matrix(R), csr_matrix(L)])
    bub = np.concatenate([np.zeros(2 * nx), np.zeros(len(out)), [1]])
    bounds = [(None, None)] * N + [(0, None)] * (nx + len(out))
    r = linprog(c, A_ub=Aub, b_ub=bub, bounds=bounds, method='highs')
    return -r.fun


if __name__ == '__main__':
    for A in [4.0, 36 / 11]:
        for T, h in [(2.0, 0.05), (2.5, 0.025), (3.0, 0.02)]:
            J = solve(A, T, h)
            print(f"A={A:.4f} T={T} h={h} J~{J:.5f} 1/J~{1/J:.5f}", flush=True)
