"""ETI rung R2 spot check (exact rationals): the Abel identity
   sum_{i<m} mu(n) g(n) = sum_{i<m} M(n)(g(n) - g(n+1)) + M(D+m) g(D+m+1) - M(D) g(D+1),  n = D+1+i,
and the partial-sum bound the Lean proof proves for EVERY m (abs_tail_le),
   |sum_{D<n<=D+m} mu(n)/n^k| <= C (k/(k-a) + 2) D^(a-k),
with C = max_{1<=n<=D+m} |M(n)|/n^a taken from the TRUE Mertens function (checks the shape, not RH).
Exponents a in {0, 1} keep D^(a-k) rational. Every (k, a, D, m) in the grid is checked.
Plants (must FAIL somewhere in the grid): exponent a-k-1 in place of a-k; Abel identity without the
-M(D) g(D+1) term. (Not a plant: the constant k/(k-a) without the +2 may still hold numerically.)
Run: python3 -I controls/eti_r2_spot.py"""
import sys
from fractions import Fraction as F

NMAX = 3000

def mobius_upto(n):
    mu = [1] * (n + 1); mu[0] = 0
    is_p = [True] * (n + 1)
    for p in range(2, n + 1):
        if is_p[p]:
            for k in range(2 * p, n + 1, p): is_p[k] = False
            for k in range(p, n + 1, p): mu[k] = -mu[k]
            for k in range(p * p, n + 1, p * p): mu[k] = 0
    return mu

mu = mobius_upto(NMAX + 2)
M = [0] * (NMAX + 3)
for n in range(1, NMAX + 3): M[n] = M[n - 1] + mu[n]

def check(k, a, D, mmax, expo_shift=0, abel_variant="true"):
    """returns (abel_ok, bound_ok) over m = 0..mmax"""
    g = lambda n: F(1, n ** k)
    lhs = F(0); inner = F(0); Cmax = F(0)
    for n in range(1, D + 1):
        Cmax = max(Cmax, F(abs(M[n])) / F(n) ** a)
    abel_ok = bound_ok = True
    for m in range(0, mmax + 1):
        if m > 0:
            n = D + m
            lhs += mu[n] * g(n)
            inner += M[n] * (g(n) - g(n + 1))
            Cmax = max(Cmax, F(abs(M[n])) / F(n) ** a)
        rhs = inner + M[D + m] * g(D + m + 1) - (M[D] * g(D + 1) if abel_variant == "true" else 0)
        if lhs != rhs: abel_ok = False
        e = a - k + expo_shift  # integer exponent
        bound = Cmax * (F(k, 1) / (k - a) + 2) * (F(D) ** e)
        if abs(lhs) > bound: bound_ok = False
    return abel_ok, bound_ok

grid = [(k, a, D) for k in (2, 3) for a in (0, 1) for D in (1, 2, 3, 5, 10, 31, 100, 500)]
fails = []
for (k, a, D) in grid:
    ab, bd = check(k, a, D, NMAX - D)
    if not (ab and bd): fails.append((k, a, D, ab, bd))
print(f"true statement: {len(grid)} (k,a,D) cells, m up to {NMAX}-D, failures {fails}")
ok = not fails

plant_expo = [c for c in grid if not check(*c, NMAX - c[2], expo_shift=-1)[1]]
print(f"plant exponent a-k-1: FAILS in {len(plant_expo)} of {len(grid)} cells")
plant_abel = [c for c in grid if not check(*c, 50, abel_variant="drop")[0]]
print(f"plant Abel without -M(D)g(D+1): FAILS in {len(plant_abel)} of {len(grid)} cells")
ok = ok and len(plant_expo) > 0 and len(plant_abel) > 0
print("PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
