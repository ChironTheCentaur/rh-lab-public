"""BG2 numeric spot check (mpmath, not a proof; the proof is PowerfulFC/PsiSum.lean).

1. Fourier series of P(x) = {x}^2 - {x} + 1/6:  sum_{h>=1} cos(2 pi h x)/h^2 = pi^2 P(x)
   (partial sum to H0 terms, tail <= 1/H0 stated).
2. Sandwich: (P(x+D) - P(x))/(2D) - D/2 <= psi(x) <= (P(x) - P(x-D))/(2D) + D/2 for 0 < D <= 1.
3. The Lean bound abs_sum_psi_le on the two BG1 sums, one dyadic block [M, 2M) at a time:
     Psi1: f(b) = sqrt(y) b^(-3/2), f'' = (15/4) sqrt(y) b^(-7/2)
     Psi2: g(a) = y^(1/3) a^(-2/3),  g'' = (10/9) y^(1/3) a^(-8/3)
   lam = f''(right end), alpha = f''(left end)/lam; claim |sum psi| <= (1/2 + 4 alpha) N lam^(1/3) + 7 lam^(-1/2).
4. BG3 exponent bookkeeping in exact rationals (the arithmetic quoted in).
Plants (each must be CAUGHT): pi in place of pi^2; sandwich without the D/2 slack; the bound divided by 1000;
a wrong BG3 exponent (1/5 or 1/6 for 1/7 on Psi1).
"""
from fractions import Fraction as F
from mpmath import mp, mpf, pi, cos, frac, sqrt, cbrt, floor
mp.dps = 30

def psi(t): return frac(t) - mpf(1) / 2
def P(x): f = frac(x); return f * f - f + mpf(1) / 6

ok = True
def report(name, cond):
    global ok
    print(("ok    " if cond else "FAIL  ") + name)
    ok = ok and cond

# 1. Fourier series
H0 = 20000
xs = [mpf(k) / 37 + mpf('0.0123') for k in range(-20, 21)]
worst = mpf(0); worst_plant = mpf(10)
for x in xs:
    s = sum(cos(2 * pi * h * x) / h ** 2 for h in range(1, H0 + 1))
    worst = max(worst, abs(s - pi ** 2 * P(x)))
    worst_plant = min(worst_plant, abs(s - pi * P(x)) if abs(P(x)) > mpf('0.01') else mpf(10))
report(f"Fourier: max |partial - pi^2 P| = {float(worst):.2e} <= tail bound {1/H0:.1e} on {len(xs)} points", worst <= mpf(1) / H0)
report(f"plant pi for pi^2 CAUGHT (min deviation {float(worst_plant):.3f} > tail)", worst_plant > mpf(1) / H0)

# 2. Sandwich
viol = 0; plant_viol = 0; n = 0
for k in range(400):
    x = mpf(k) * mpf('0.0731') - 7
    for D in [mpf('0.001'), mpf('0.05'), mpf('0.3'), mpf('0.5'), mpf(1)]:
        n += 1
        lo = (P(x + D) - P(x)) / (2 * D) - D / 2
        hi = (P(x) - P(x - D)) / (2 * D) + D / 2
        if not (lo <= psi(x) + mpf(10) ** -25 and psi(x) <= hi + mpf(10) ** -25): viol += 1
        lo0 = (P(x + D) - P(x)) / (2 * D); hi0 = (P(x) - P(x - D)) / (2 * D)
        if not (lo0 <= psi(x) + mpf(10) ** -25 and psi(x) <= hi0 + mpf(10) ** -25): plant_viol += 1
report(f"sandwich holds on {n} (x, D) cases (violations {viol})", viol == 0)
report(f"plant 'no D/2 slack' CAUGHT ({plant_viol} violations)", plant_viol > 0)

# 3. Bound on dyadic blocks of Psi1, Psi2
def blocks(Z):
    M = 1
    while M <= Z:
        yield M, min(2 * M - 1, Z)
        M *= 2

maxratio = mpf(0); plant_caught = False; cases = 0
for y in [mpf(10) ** e for e in (5, 7, 9, 11, 13)] + [mpf('123456789.5'), mpf('9.87e10')]:
    Z = int(floor(y ** (mpf(1) / 5)))
    for name, fn, f2 in [("Psi1", lambda b: sqrt(y) * mpf(b) ** (-mpf(3) / 2), lambda b: mpf(15) / 4 * sqrt(y) * mpf(b) ** (-mpf(7) / 2)),
                         ("Psi2", lambda a: cbrt(y) * mpf(a) ** (-mpf(2) / 3), lambda a: mpf(10) / 9 * cbrt(y) * mpf(a) ** (-mpf(8) / 3))]:
        for lo, hi in blocks(Z):
            N = hi - lo + 1
            lam = f2(hi); alpha = f2(lo) / lam
            S = abs(sum(psi(fn(b)) for b in range(lo, hi + 1)))
            bound = (mpf(1) / 2 + 4 * alpha) * N * lam ** (mpf(1) / 3) + 7 / sqrt(lam)
            cases += 1
            maxratio = max(maxratio, S / bound)
            if S > bound / 1000: plant_caught = True
report(f"abs_sum_psi_le on {cases} dyadic blocks: max |sum psi| / bound = {float(maxratio):.4f} <= 1", maxratio <= 1)
report("plant 'bound / 1000' CAUGHT", plant_caught)

# 4. BG3 exponent bookkeeping (exact)
# Psi1 block N: N lam^{1/3}, lam = y^{1/2} N^{-7/2}: exponent of N is 1 - 7/6 = -1/6; crossover with trivial N at y^{1/7}
e1 = F(1, 6) / (1 + F(1, 6))                      # y^{1/6} N^{-1/6} = N  =>  N = y^{(1/6)/(7/6)}
e2 = F(1, 9) + F(1, 9) * F(1, 5)                  # Psi2 top block y^{1/9} N^{1/9} at N = y^{1/5}
e3 = -F(1, 4) + F(7, 4) * F(1, 5)                 # Psi1 lam^{-1/2} at N = y^{1/5}
e4 = -F(1, 6) + F(4, 3) * F(1, 5)                 # Psi2 lam^{-1/2} at N = y^{1/5}
# d-sum: sum_{d <= x^{1/6}} (x/d^6)^e ~ x^e * x^{(1 - 6e)/6} = x^{1/6} holds for EVERY e < 1/6 (the d-sum
# grows like D^{1-6e}); at e = 1/6 it picks up a log and above it the d = 1 term x^e > x^{1/6} wins.
# So the only thing to check is e < 1/6 for each block exponent.
good = lambda e: e < F(1, 6)
report(f"Psi1 block max y^{e1} (want 1/7)", e1 == F(1, 7))
report(f"Psi2 block max y^{e2} (want 2/15)", e2 == F(2, 15))
report(f"lam^(-1/2) terms y^{e3}, y^{e4} (want 1/10)", e3 == F(1, 10) and e4 == F(1, 10))
report("all block exponents < 1/6, so each d-sum is O(x^{1/6}) with no log", all(good(e) for e in (e1, e2, e3, e4)))
report("plant 'Psi1 block exponent 1/5' CAUGHT", not good(F(1, 5)))
report("plant 'Psi1 block exponent 1/6' CAUGHT (log case)", not good(F(1, 6)))

print("PASS" if ok else "FAIL")
raise SystemExit(0 if ok else 1)
