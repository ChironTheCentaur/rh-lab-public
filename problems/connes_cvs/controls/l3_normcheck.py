#!/usr/bin/env python3
# FLOAT sanity check, NOT a certificate (run: PYTHONPATH=$HOME/.cache/labkit-pydeps python3 controls/l3_normcheck.py).
# Expected: every ratio Bent/(M0/S0) close to L/4 = log(2)/4 (printed last); deviations come from the tail truncation.
# Numerical (float, NOT a certificate) check of the L3 normalisation: Bent_nm = literatureRHS(conv(cut cos_n, cut cos_m))
# at L = log 2 versus M0[n][m]/S0 from the generated WeilX2N20.lean.
import re, sys, mpmath as mp
mp.mp.dps = 20
L = mp.log(2)
src = open(__import__('pathlib').Path(__file__).resolve().parent.parent / 'ConnesCvS' / 'WeilX2N20.lean').read()
m0 = re.search(r'def M0 : List \(List ℤ\) :=\s*(\[.*?\]\])', src, re.S).group(1)
M0 = eval(m0)
S0 = 2 ** 40
cc = lambda n: 2 * mp.pi * n / L
def E(n, z):  # int_{-L/2}^{L/2} cos(c y) e^{i z y} dy, z complex
    c = cc(n)
    f = lambda d: (L / 2 if d == 0 else mp.sin(d * L / 2) / d)
    return f(z - c) + f(z + c)
def gb(r):
    return mp.re(mp.digamma(mp.mpf(1) / 4 + 1j * r / 2)) - mp.log(mp.pi)
def bent(n, m, R=4000):
    pole = 2 * E(n, 1j / 2) * E(m, 1j / 2)
    P = 4 * mp.pi / L
    pts = [0] + [P * k for k in range(1, int(R / P) + 1)]
    R = pts[-1]
    I = 2 * mp.quad(lambda r: mp.re(E(n, r) * E(m, r)) * gb(r), pts)
    tail = 2 * 2 * (-1) ** (n + m) * (mp.log(R / 2) + 1) / R   # leading-order tail of int_R^inf (both sides)
    arch = (I + tail) / (2 * mp.pi)
    return mp.re(pole) + arch, mp.re(pole), arch
for (n, m) in [(0, 0), (0, 1), (1, 1), (2, 5), (3, 3)]:
    b, p, a = bent(n, m)
    r = mp.mpf(M0[n][m]) / S0
    print(n, m, 'Bent', mp.nstr(b, 10), 'M0/S0', mp.nstr(r, 10), 'ratio', mp.nstr(b / r, 8), 'pole', mp.nstr(p, 6), 'arch', mp.nstr(a, 6))
print('L/4 =', mp.nstr(L / 4, 8))
