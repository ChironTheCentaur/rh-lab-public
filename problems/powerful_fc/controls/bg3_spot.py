"""BG3 spot check (numerical sanity, not a certificate; the certificate is PowerfulFC/Dyadic.lean).

Evaluates Psi1(y) = sum_{b<=y^(1/5)} psi(sqrt(y/b^3)) and Psi2(y) = sum_{a<=y^(1/5)} psi((y/a^2)^(1/3)) at 60 digits
on a log grid and prints max |Psi1|/y^(1/7), |Psi2|/y^(2/15): these should stay bounded (the Lean constants are far
larger). Plant: the same ratio against the trivial-bound size y^(1/5)/2 must be <= 1, and |Psi| computed with psi
replaced by fract (a planted bias, mean 1/2) must grow like y^(1/5)/2, i.e. its ratio to y^(1/7) must exceed the
real one by a factor > 3 at the top of the grid; if not, the evaluator cannot tell a biased sum from a cancelling one.
"""
import sys
from mpmath import mp, mpf, floor, sqrt, cbrt
mp.dps = 60

def psums(y, f):
    Z = int(floor(y ** (mpf(1) / 5)))
    s1 = sum(f(sqrt(y / mpf(b) ** 3)) for b in range(1, Z + 1))
    s2 = sum(f(cbrt(y / mpf(a) ** 2)) for a in range(1, Z + 1))
    return Z, s1, s2

psi = lambda t: t - floor(t) - mpf(1) / 2
fr = lambda t: t - floor(t)
ok = True
r1m = r2m = mpf(0)
for e in range(0, 61):
    y = mpf(10) ** (mpf(e) / 4)
    Z, s1, s2 = psums(y, psi)
    r1 = abs(s1) / y ** (mpf(1) / 7); r2 = abs(s2) / y ** (mpf(2) / 15)
    r1m = max(r1m, r1); r2m = max(r2m, r2)
    if abs(s1) > mpf(Z) / 2 or abs(s2) > mpf(Z) / 2:
        ok = False; print("trivial bound violated at y=", y)
print(f"grid y=10^(k/4), k=0..60: max |Psi1|/y^(1/7) = {mp.nstr(r1m, 6)}, max |Psi2|/y^(2/15) = {mp.nstr(r2m, 6)}")
y = mpf(10) ** 15
Z, b1, b2 = psums(y, fr)
pb = abs(b1) / y ** (mpf(1) / 7)
print(f"plant (fract, biased) at y=1e15: |sum|/y^(1/7) = {mp.nstr(pb, 6)} vs real max {mp.nstr(r1m, 6)}")
if not pb > 3 * r1m:
    ok = False; print("PLANT NOT SEPARATED")
print("PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
