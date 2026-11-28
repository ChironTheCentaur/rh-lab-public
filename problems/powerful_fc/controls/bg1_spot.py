"""BG1 numeric spot check (mpmath, not a proof).

S(y) = #{(a,b) >= 1 : a^2 b^3 <= y} by exact enumeration, against
  zeta(3/2) sqrt(y) + zeta(2/3) y^(1/3) - sum_{b<=z} psi(sqrt(y/b^3)) - sum_{a<=w} psi((y/a^2)^(1/3)) + E,
claim |E| <= 1/2 + w/z + (4/9) z/w whenever z, w >= 1 and z^3 w^2 = y; and the exact identity
  E = 1/4 - psi(z) psi(w) + sqrt(y) R1 + y^(1/3) R2  (R1, R2 the BG0 remainders).
Also Q(N) = sum_d mu(d) S(N / d^6) (exact integers). Plants must be CAUGHT.
"""
import sys
from mpmath import mp, mpf, zeta, sqrt, cbrt, floor, frac
mp.dps = 40

def isqrt(n):
    import math
    return math.isqrt(n)

def S_exact(N):
    c = 0; b = 1
    while b ** 3 <= N:
        c += isqrt(N // b ** 3); b += 1
    return c

def psi(t): return frac(t) - mpf(1) / 2
Z32 = zeta(mpf(3) / 2); Z23 = zeta(mpf(2) / 3)

def formula(y, z, w, sign1=1, sign2=1):
    s1 = sum(psi(sqrt(y / b ** 3)) for b in range(1, int(floor(z)) + 1))
    s2 = sum(psi(cbrt(y / a ** 2)) for a in range(1, int(floor(w)) + 1))
    return Z32 * sqrt(y) + Z23 * cbrt(y) - sign1 * s1 - sign2 * s2

def bg0_R(z, w):
    Z = int(floor(z)); W = int(floor(w))
    R1 = sum(mpf(b) ** (-mpf(3) / 2) for b in range(1, Z + 1)) - (Z32 - 2 * z ** (-mpf(1) / 2) - psi(z) * z ** (-mpf(3) / 2))
    R2 = sum(mpf(a) ** (-mpf(2) / 3) for a in range(1, W + 1)) - (3 * cbrt(w) + Z23 - psi(w) * w ** (-mpf(2) / 3))
    return R1, R2

def check(y, z, w, **kw):
    N = int(floor(y)); Sy = S_exact(N)
    E = Sy - formula(y, z, w, **kw)
    bound = mpf(1) / 2 + w / z + mpf(4) / 9 * z / w
    R1, R2 = bg0_R(z, w)
    resid = E - (mpf(1) / 4 - psi(z) * psi(w) + sqrt(y) * R1 + cbrt(y) * R2)
    return E, bound, resid

def mu(n):
    r = 1; p = 2
    while p * p <= n:
        if n % p == 0:
            n //= p
            if n % p == 0: return 0
            r = -r
        p += 1
    return -r if n > 1 else r

def powerful(n):
    p = 2; m = n
    while p * p <= m:
        if m % p == 0:
            if n % (p * p): return False
            while m % p == 0: m //= p
        p += 1
    return m == 1 or n % (m * m) == 0

ok = True; worst = mpf(0); wr = mpf(0); cases = 0; TOL = mpf(10) ** -20
ys = [mpf(v) for v in [1, 1.5, 2, 7.3, 10, 64, 99.9, 1000, 12345.6, 1e5, 3.3e6, 1e8]]
for y in ys:
    for (z, w) in [(y ** (mpf(1)/5), y ** (mpf(1)/5)), (mpf(1), sqrt(y)), (cbrt(y), mpf(1)),
                   (y ** (mpf(1)/4), sqrt(y / (y ** (mpf(3)/4))))]:
        if z < 1 or w < 1: continue
        assert abs(z ** 3 * w ** 2 - y) <= y * mpf(10) ** -30
        E, bd, r = check(y, z, w); cases += 1
        worst = max(worst, abs(E) / bd); wr = max(wr, abs(r))
        if abs(E) > bd or abs(r) > TOL: ok = False; print("FAIL", y, z, w, E, bd, r)
print(f"identity: {cases} (y,z,w) cases, max |E|/bound = {float(worst):.4f}, max |exact-identity residual| = {float(wr):.2e}")

# Mobius over sixth powers, exact integers
for N in [1, 63, 64, 65, 729, 4096, 5000, 46656, 100000]:
    Q = sum(1 for n in range(1, N + 1) if powerful(n))
    rhs = sum(mu(d) * S_exact(N // d ** 6) for d in range(1, N + 1) if d ** 6 <= N)
    if Q != rhs: ok = False; print("MOBIUS FAIL", N, Q, rhs)
print("mobius: 9 N values checked")

# plants
plants = {}
def broken(**kw):  # a plant is caught iff the exact identity fails at some test point
    for y in ys[2:]:
        z = w = y ** (mpf(1) / 5)
        if abs(check(y, z, w, **kw)[2]) > TOL: return True
    return False
plants["sign flip on b-sum"] = broken(sign1=-1)
plants["sign flip on a-sum"] = broken(sign2=-1)
def wrong_zw():
    for y in ys[2:]:
        z = w = y ** (mpf(1) / 4)   # z^3 w^2 = y^(5/4) != y
        if abs(check(y, z, w)[2]) > TOL: return True
    return False
plants["z=w=y^(1/4), z^3w^2!=y"] = wrong_zw()
Q = sum(1 for n in range(1, 5001) if powerful(n))
plants["mobius without mu (all +1)"] = Q != sum(S_exact(5000 // d ** 6) for d in range(1, 5))
plants["mobius over d^4 not d^6"] = Q != sum(mu(d) * S_exact(5000 // d ** 4) for d in range(1, 10))
for k, v in plants.items():
    print(("CAUGHT " if v else "MISSED ") + k)
    ok = ok and v
print("PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
