"""R5d EVIDENCE check of Lemma T'-lo (explicit form) and of the T' shape on a truncated law (floats).
nu = law of sum_{Y<p<=P} B_p a_p, a_p = -log(1-1/p), computed on a lattice of step 2^-LG restricted to [0, W)
(exact restriction: all terms are >= 0). Each a_p is rounded to the lattice (error <= half a cell), so a sum of n chosen
primes moves by <= n/2 cells; the lower-bound test uses the inner interval shrunk by 64 cells, valid for n <= 128.
The number of chosen primes in (30, 20000] has mean sum 1/p < 1.1, so n > 128 carries negligible mass (Chernoff).
Float summation error is ~1e-13 relative; the worst printed lhs/rhs margin is far larger. Lemma T'-lo (R5D.md section 1) holds for this truncated law verbatim.
Usage: python3 -I r5d/spike_check.py [--plant P1|P2]
P1 (planted bug): the prime window is [x, x+2h] instead of [x, x+h].  P2: the factor (1-4/K) and the shift r are dropped
and Pi(y,Q) is replaced by Pi(y,1/d)*2.  Each plant must make at least one configuration FAIL."""
import sys, math
import numpy as np
Y, P, LG, W = 30, 20000, 22, 0.08
plant = sys.argv[2] if len(sys.argv) > 2 and sys.argv[1] == '--plant' else None
sv = np.ones(P + 1, bool); sv[:2] = False
for i in range(2, int(P ** 0.5) + 1):
    if sv[i]: sv[i * i::i] = False
pr = [int(p) for p in np.flatnonzero(sv) if p > Y]
a = {p: -math.log1p(-1.0 / p) for p in pr}
dl = 2.0 ** -LG; N = int(W / dl)
arr = np.zeros(N); arr[0] = 1.0
for p in pr:
    k = int(round(a[p] / dl)); new = arr * (1 - 1.0 / p)
    if k < N: new[k:] += arr[:N - k] / p
    arr = new
cum = np.concatenate([[0.0], np.cumsum(arr)])
slack = 64 * dl
def mass(lo, hi, sl=slack):            # lattice mass on [lo+sl, hi-sl] (inner, conservative for a lower-bound test)
    i0 = int(math.ceil((lo + sl) / dl)); i1 = int(math.floor((hi - sl) / dl))
    return cum[i1 + 1] - cum[i0] if i1 >= i0 else 0.0
def Pi(y, x): return math.prod(1 - 1.0 / p for p in pr if y < p <= x)
def S(x, h, Q, wmul=1.0): return sum(1.0 / p for p in pr if p <= Q and x <= a[p] <= x + wmul * h)
def rhs(d, h, eta, K):
    Q = K / (eta * d)
    if plant == 'P2': return 2 * Pi(Y, 1 / d) * S(d, h, Q)
    xs = [d, d - eta * d] + [a[p] + 1e-15 for p in pr if d - eta * d <= a[p] + 1e-15 <= d]
    wm = 2.0 if plant == 'P1' else 1.0
    return (1 - 4.0 / K) * Pi(Y, min(Q, P)) * min(S(x, h, Q, wm) for x in xs)
fails = 0; n = 0; worst = None
print('# Lemma T\'-lo explicit form on nu_(%d,%d], lattice 2^-%d, slack %d cells%s' % (Y, P, LG, 64, ', PLANT ' + plant if plant else ''))
print('# d h/d eta K   lhs   rhs   lhs/rhs')
for d in [0.002, 0.004, 0.008, 0.016, 0.03]:
    for hk, h in [('d^1.4', d ** 1.4), ('d/8', d / 8), ('d/2', d / 2), ('d', d)]:
        for eta in [0.25, 0.5]:
            for K in [8, 16, 64]:
                L = mass(d, d + h); R = rhs(d, h, eta, K); n += 1
                ok = L >= R; fails += (not ok)
                q = L / R if R > 0 else float('inf')
                if worst is None or q < worst[0]: worst = (q, d, hk, eta, K)
                print('%s %.3f %-5s %.2f %2d %.6e %.6e %s' % ('ok  ' if ok else 'FAIL', d, hk, eta, K, L, R, '%.3f' % q if R > 0 else 'inf'))
print('configs %d fails %d worst lhs/rhs %.3f at d=%.3f h=%s eta=%.2f K=%d' % ((n, fails) + worst))
print('# shape (point estimates, no slack): nu[d,d+h] * d log(1/d) / (Pi(Y,1/d) h), for d^1.5 <= h <= d (Lemma T\' says in [1/4 - o(1), C_up] as d -> 0)')
for d in [0.001, 0.002, 0.004, 0.008, 0.016]:
    row = []
    for h in [d ** 1.5, d ** 1.4, d / 8, d / 2, d]:
        row.append('%.3f' % (mass(d, d + h, 0.0) * d * math.log(1 / d) / (Pi(Y, 1 / d) * h)))
    print('d=%.3f' % d, ' '.join(row))
if plant: print('PLANT %s caught in %d of %d configs' % (plant, fails, n))
else: print('SPIKECHECK PASS' if fails == 0 else 'SPIKECHECK FAIL')
