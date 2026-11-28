#!/usr/bin/env python3
"""BG4 numeric spot check: Q(x) - A x^{1/2} - B x^{1/3} is O(x^{1/6}) on sample x, and planted wrong
statements (B dropped, A/B swapped, B scaled by 1.02) are caught. BLIND: a sample cannot tell the error exponent
1/6 from a slightly smaller one; that plant is in Lean (controls/PowerfulFCPlant.lean, plant14).

    python3 -I controls/bg4_spot.py      (needs mpmath)

Q(x) is counted exactly as sum_{b <= x^{1/3}, b squarefree} isqrt(floor(x) // b^3) (PowerfulFC.Count), independently
of the Lean proof. Exit 0 iff the true ratio |err|/x^{1/6} stays <= 2 and every plant is CAUGHT.
"""
import math, sys
import mpmath as mp
mp.mp.dps = 30
A = mp.zeta(1.5) / mp.zeta(3)
B = mp.zeta(mp.mpf(2) / 3) / mp.zeta(2)

def squarefree_upto(n):
    sf = [True] * (n + 1)
    for p in range(2, int(n ** 0.5) + 1):
        for m in range(p * p, n + 1, p * p):
            sf[m] = False
    return sf

def Q(N):
    K = round(N ** (1 / 3)) + 2
    while K ** 3 > N:
        K -= 1
    sf = squarefree_upto(K)
    return sum(math.isqrt(N // b ** 3) for b in range(1, K + 1) if sf[b])

def brute(N):
    def powerful(n):
        m, p = n, 2
        while p * p <= m:
            if m % p == 0:
                e = 0
                while m % p == 0:
                    m //= p; e += 1
                if e == 1:
                    return False
            p += 1
        return m == 1
    return sum(1 for n in range(1, N + 1) if powerful(n))

ok = True
for N in (1, 100, 5000):
    if Q(N) != brute(N):
        print(f"COUNT MISMATCH at {N}"); ok = False
xs = [10 ** k for k in range(2, 16)] + [7 * 10 ** k + 3 for k in range(3, 15)]
worst = 0
rows = []
for N in xs:
    q = Q(N)
    x = mp.mpf(N)
    err = q - A * mp.sqrt(x) - B * mp.cbrt(x)
    ratio = abs(err) / x ** (mp.mpf(1) / 6)
    worst = max(worst, ratio)
    rows.append((N, q, err, ratio))
    print(f"x={N:>17} Q={q:>10} err={mp.nstr(err, 8):>14} |err|/x^(1/6)={mp.nstr(ratio, 6)}")
print(f"worst true ratio {mp.nstr(worst, 6)}")
if worst > 2:
    ok = False

def caught(name, vals, bound):
    c = max(vals) > bound
    print(f"plant {name}: max {mp.nstr(max(vals), 6)} vs bound {bound}: {'CAUGHT' if c else 'MISSED'}")
    return c

big = [r for r in rows if r[0] >= 10 ** 8]
plants = [
    caught("B dropped (error /x^(1/6))", [abs(r[1] - A * mp.sqrt(r[0])) / mp.mpf(r[0]) ** (mp.mpf(1) / 6) for r in big], 2),
    caught("A,B swapped (error /x^(1/6))", [abs(r[1] - B * mp.sqrt(r[0]) - A * mp.cbrt(r[0])) / mp.mpf(r[0]) ** (mp.mpf(1) / 6) for r in big], 2),
    caught("B scaled by 1.02 (error /x^(1/6))", [abs(r[1] - A * mp.sqrt(r[0]) - mp.mpf("1.02") * B * mp.cbrt(r[0])) / mp.mpf(r[0]) ** (mp.mpf(1) / 6) for r in big], 2),
]
ok = ok and all(plants)
print("PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
