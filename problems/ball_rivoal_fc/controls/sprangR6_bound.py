"""R6 control (exact rational arithmetic): Sprang's R_n^{(D)}(t) at t = m + 1 + j/D.

Checks, for small D, n, s, every m < MMAX and every j <= D:
  (V) R(m+1+j/D) = 0 when m + 2 <= n                                 (sprangR_eq_zero_lattice)
  (B) 0 <= R(t) <= (3/4^n)^(s-s0) * D^(6(D-1)n) * 3^(3Dn+1) / t^(3D+1)  for t >= n, s0 = 3D+1
                                                                       (sprangR_le)
  (A) n!/prod_{j=0}^{n}(n+j) <= 3/4^n for 1 <= n <= 60                   (factorial_div_piN_le)
The termwise bound (B) has slack (it is crude), so the plants attack its sharp pieces, each must fail somewhere:
  plant V': vanishing already at m + 1 = n (false: those terms are the positive ones),
  plant A5: rate 5^n in (A) instead of 4^n.
Exit 0 iff (V), (B) hold everywhere tested and each plant is caught.
"""
from fractions import Fraction as F
from math import factorial
import sys

def R(D, n, s, t):
    num = F(1)
    for j in range(3 * D * n + 1):
        num *= t - n + F(j, D)
    den = F(1)
    for j in range(n + 1):
        den *= (t + j) ** (s + 1)
    return F(D) ** (6 * (D - 1) * n) * F(factorial(n)) ** (s - (3 * D - 1)) * num / den

def bound(D, n, s, t, rate=4, ex=None):
    s0 = 3 * D + 1
    ex = 3 * D + 1 if ex is None else ex
    return (F(3, rate ** n)) ** (s - s0) * F(D) ** (6 * (D - 1) * n) * F(3) ** (3 * D * n + 1) / t ** ex

ok = True; checked = 0; caught = {"V_m+1<=n": False, "A_rate5": False}
MMAX = 25
for D in (1, 2, 4):
    for n in (1, 2, 3, 4):
        for s in range(3 * D + 1, 3 * D + 6):
            for j in range(D + 1):
                for m in range(MMAX):
                    t = m + 1 + F(j, D)
                    r = R(D, n, s, t)
                    checked += 1
                    if m + 2 <= n:
                        if r != 0: ok = False; print("V FAIL", D, n, s, j, m, r)
                        continue
                    assert t >= n
                    if not (0 <= r <= bound(D, n, s, t)):
                        ok = False; print("B FAIL", D, n, s, j, m)
                    if m + 1 == n and r != 0: caught["V_m+1<=n"] = True
for n in range(1, 61):
    P = 1
    for j in range(n + 1): P *= n + j
    a = F(factorial(n), P)
    checked += 1
    if not a <= F(3, 4 ** n): ok = False; print("A FAIL", n)
    if a > F(3, 5 ** n): caught["A_rate5"] = True
print(f"checked {checked} points; true bound holds: {ok}; plants caught: {caught}")
sys.exit(0 if ok and all(caught.values()) else 1)
