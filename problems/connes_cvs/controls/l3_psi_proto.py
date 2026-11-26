# Float prototype (NOT a certificate): Bent(log 2) n m via the digamma closed form of the j-series
# (gamma stays: -gamma k(0) from the bracket), compared with M0/2^40 over ALL 21x21 entries; reports the slack against the box radius 2^-20.
import re, mpmath as mp
mp.mp.dps = 40
L = mp.log(2)
src = open('problems/connes_cvs/ConnesCvS/WeilX2N20.lean').read()
M0 = eval(re.search(r'def M0 : List \(List ℤ\) :=\s*(\[.*?\]\])', src, re.S).group(1))
S0 = mp.mpf(2) ** 40
cc = lambda n: 2 * mp.pi * n / L
def E(n, z):
    c = cc(n); f = lambda d: (L / 2 if d == 0 else mp.sin(d * L / 2) / d)
    return f(z - c) + f(z + c)
def terms(n, m):
    """Ik(b) = sum w * T(c, b), T in C (cos), S (sin), V (v cos)."""
    sg = (-1) ** (n + m); cn, cm = cc(n), cc(m); t = []
    if n == 0 and m == 0: t += [('C', 0, L), ('V', 0, -1)]
    else: t += [('S', cm, -sg / (cn + cm)), ('S', cn, -sg / (cn + cm))]
    if n == m: t += [('C', cm, L), ('V', cm, -1)]
    else: t += [('S', cm, sg / (cn - cm)), ('S', cn, -sg / (cn - cm))]
    return t
def base(kind, c, b):
    if kind == 'C': return b * (1 - mp.power(2, -b)) / (b * b + c * c)
    if kind == 'S': return c * (1 - mp.power(2, -b)) / (b * b + c * c)
    return -mp.diff(lambda bb: base('C', c, bb), b)
def Ik(n, m, b): return mp.fsum(w * base(k, c, b) for k, c, w in terms(n, m))
def Bpart(kind, c, b):  # Ik = A(b) - 2^{-b} B(b)
    if kind == 'C': return b / (b * b + c * c)
    if kind == 'S': return c / (b * b + c * c)
    d = (c * c - b * b) / (b * b + c * c) ** 2   # d/db [b/(b^2+c^2)]
    return L * b / (b * b + c * c) - d
def Phi(z): return mp.digamma(z) + mp.euler
def bent(n, m):
    pole = E(n, 1j / 2) * E(m, 1j / 2) + E(n, -1j / 2) * E(m, -1j / 2)
    K0 = L if n == m == 0 else (L / 2 if n == m else 0)
    T = terms(n, m)
    assert abs(sum(w for k, c, w in T if k == 'C') / 2 - K0) < 1e-30
    A = 0
    for k, c, w in T:
        z = mp.mpf(5) / 4 + 1j * c / 2
        if k == 'C': A += w * mp.re(Phi(z)) / 2
        elif k == 'S': A += -w * mp.im(Phi(z)) / 2   # sum_j c/(b_j^2+c^2) = (1/2) Im psi ... sign checked numerically below
        else: A += -w * mp.re(mp.psi(1, z)) / 4
    G = mp.nsum(lambda j: mp.power(2, -(2 * j + mp.mpf(5) / 2)) * mp.fsum(w * Bpart(k, c, 2 * j + mp.mpf(5) / 2) for k, c, w in T), [0, mp.inf])
    ser = 2 * mp.pi * (A + G)
    arch = (-mp.euler - mp.log(mp.pi)) * 2 * mp.pi * K0 - 2 * mp.pi * Ik(n, m, mp.mpf(1) / 2) + ser
    return mp.re(pole) + arch / (2 * mp.pi)
# sign check of the S sum on one c
c = cc(3); s1 = mp.nsum(lambda j: c / ((2 * j + 2.5) ** 2 + c * c), [0, mp.inf]); print('S-sum check', mp.nstr(s1 + mp.im(Phi(1.25 + 1j * c / 2)) / 2, 3), mp.nstr(s1 - mp.im(Phi(1.25 + 1j * c / 2)) / 2, 3))
worst = 0; arg = None
for n in range(21):
    for m in range(n, 21):
        d = 4 / L * bent(n, m) - mp.mpf(M0[n][m]) / S0
        if abs(d) > worst: worst, arg = abs(d), (n, m)
print('worst |(4/L)Bent - M0/2^40| =', mp.nstr(worst, 4), 'at', arg, '; box radius 2^-20 =', mp.nstr(mp.mpf(2) ** -20, 4))
