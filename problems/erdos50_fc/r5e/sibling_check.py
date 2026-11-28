"""R5e EVIDENCE (floats): the top-sibling comb next to own-spike candidate cells.
Usage (from problems/erdos50_fc): python3 -I r5e/sibling_check.py [--plant P1|P2|P3]    (numpy; ~1-2 min, ~3 GB)

Setting (R5D.md section 2-3, R5E.md section 2): level j, h = 2^-j, target density L, theta = 0.72. A candidate pair
(m, J): m squarefree, J = [kh, (k+1)h) with d = kh - u_m in [2h, h^theta] and l_m(d) = e^-gamma/(phi(m) d log^2(1/d))
in [L, 2L). Top siblings of m: m' = (m/P) p', P = P(m), p' prime not dividing m; u_m' = u_m - a_P + a_p'.
For a uniform random sample of the m with a nonempty candidate range (so cell counts are Lambda-weighted), this
script counts, for every candidate cell, the top siblings with u_m' in J and in N_j(J) = [kh - h, kh + 2h].

Checks (the script prints SIBCHECK PASS only if all hold):
  C1 per m, the PROVED inequality of Proposition Sigma(a):  sum_J sib_N(m, J) <= 4 (1 + |D_m^+| P^2),
     D_m^+ = [min d - h, max d + 2h] over m's candidate cells.
  C2 per m with P(m)^2 d_m <= 1 (d_m = sup D_m): sum_J sib_N(m, J) <= 14 (Proposition Sigma(a), K = 1).
  The plants must be caught: P1 (C1's bound without the 4 and divided by log P), P2 (C1's P^2 replaced by P),
  P3 (C2's restriction P(m)^2 d_m <= 1 dropped, so the bound 14 is applied to every m).
Also printed (EVIDENCE, no pass/fail): the Lambda-weighted fraction of candidate cells with P(m)^2 d_m > 1, the
top-sibling hazard among cells with P(m)^2 d_m <= 1, and the Dickman transfer
#{m squarefree: phi(m) in (x/2, x], P(m) > x^alpha} / #{...} against log(1/alpha) (R5E.md Lemma Phi).
Floats: u_m and a_p in float64 (ulp ~ 4e-16 << h ~ 2e-10); a cell boundary within rounding of a sibling can be
misassigned. EVIDENCE only, not a certificate."""
import sys, math
import numpy as np

J_LEVEL = 32; L = 1.0; THETA = 0.72; SAMPLE = 40000; SEED = 20261127
plant = sys.argv[sys.argv.index('--plant') + 1] if '--plant' in sys.argv else None
h = 2.0 ** -J_LEVEL
EG = math.exp(-0.57721566490153286)

def ell(phim, d):
    return EG / (phim * d * math.log(1 / d) ** 2)

# largest phi(m) with any candidate: l_m(2h) >= L  =>  phi(m) <= EG/(L 2h log^2(1/2h))
XMAX = EG / (L * 2 * h * math.log(1 / (2 * h)) ** 2)
N = int(7 * XMAX)          # phi(m) > m/7 for squarefree m <= 2e7 (m/phi(m) <= prod_{p<=23} p/(p-1) < 6.2)
lpf = np.zeros(N + 1, np.int64)   # largest prime factor
phi = np.arange(N + 1, dtype=np.int64)
sqf = np.ones(N + 1, bool); sqf[0] = False
isp = np.ones(N + 1, bool); isp[:2] = False
for p in range(2, int(N ** 0.5) + 1):
    if isp[p]:
        isp[p * p::p] = False
primes = np.nonzero(isp)[0]
for p in primes:
    phi[p::p] -= phi[p::p] // p
    lpf[p::p] = p
    if p * p <= N:
        sqf[p * p::p * p] = False
apr = -np.log1p(-1.0 / primes.astype(np.float64))      # a_p, decreasing in p
neg_a = -apr                                             # increasing

ms = np.nonzero(sqf & (phi <= XMAX) & (np.arange(N + 1) >= 2))[0]
rng = np.random.default_rng(SEED)
sample = np.sort(rng.choice(ms, size=min(SAMPLE, ms.size), replace=False))

def factor(m):
    f = []
    while m > 1:
        p = int(lpf[m]); f.append(p); m //= p
    return f

def dbound(phim, target):
    """d with l_m(d) = target (l decreasing in d on (0, e^-2)); bisection in log d."""
    lo, hi = math.log(1e-30), -2.0
    for _ in range(200):
        mid = 0.5 * (lo + hi)
        if ell(phim, math.exp(mid)) > target: lo = mid
        else: hi = mid
    return math.exp(hi)

def count_in(lo_delta, hi_delta, P, mprimes, closed_hi=False):
    """#primes p' < P, p' not | m, with a_p' - a_P in [lo_delta, hi_delta) (or closed)."""
    aP = -math.log1p(-1.0 / P)
    # a_p' in [aP+lo, aP+hi)  <=>  -a_p' in (-(aP+hi), -(aP+lo)]
    lo_a, hi_a = aP + lo_delta, aP + hi_delta
    i0 = np.searchsorted(neg_a, -hi_a, side='left' if closed_hi else 'right')
    i1 = np.searchsorted(neg_a, -lo_a, side='right')
    c = int(max(0, i1 - i0))
    for q in mprimes:          # remove primes of m that fall in the window
        aq = -math.log1p(-1.0 / q)
        if q < P and lo_a <= aq and (aq <= hi_a if closed_hi else aq < hi_a):
            c -= 1
    return c

bins = [0, 0.03, 0.1, 0.3, 1, 3, 10, 1e18]
stat = {b: [0, 0, 0] for b in range(len(bins) - 1)}   # cells, cells with sibling in J, siblings in N_j summed
viol = 0; nm = 0; ncells_tot = 0; inJ_tot = 0
own_cells = 0; own_haz = 0; own_max = 0; own_viol = 0; anc_cells = 0
worst = 0.0
for m in sample:
    m = int(m); phim = int(phi[m]); f = factor(m); P = max(f)
    da, db = dbound(phim, 2 * L), dbound(phim, L)          # l in [L, 2L)  <=>  d in (da, db]
    lo, hi = max(da, 2 * h), min(db, h ** THETA)
    if lo > hi: continue
    um = float(np.sum(-np.log1p(-1.0 / np.array(f, dtype=np.float64))))
    k0 = math.floor((um + lo) / h); k1 = math.floor((um + hi) / h) + 1
    ks = [k for k in range(k0, k1 + 1) if lo <= k * h - um <= hi and ell(phim, k * h - um) >= L and ell(phim, k * h - um) < 2 * L]
    ks = [k for k in ks if da < k * h - um <= db]
    if not ks: continue
    nm += 1
    r = h * P * P / math.log(P)
    b = next(i for i in range(len(bins) - 1) if bins[i] <= r < bins[i + 1])
    sN = 0
    for k in ks:
        d = k * h - um
        inJ = count_in(d, d + h, P, f)
        nN = count_in(d - h, d + 2 * h, P, f, closed_hi=True)
        sN += nN
        if P * P * min(db, h ** THETA) <= 1: own_haz += (nN > 0)
        stat[b][0] += 1; stat[b][1] += (inJ > 0); stat[b][2] += nN
        ncells_tot += 1; inJ_tot += (inJ > 0)
    dm = min(db, h ** THETA)
    if plant == 'P3' and sN > 14: own_viol += 1          # P3: C2's restriction P^2 d_m <= 1 dropped
    if P * P * dm <= 1:
        own_cells += len(ks); own_max = max(own_max, sN); own_viol += (sN > 14)
    else:
        anc_cells += len(ks)
    dmin = min(k * h - um for k in ks) - h; dmax = max(k * h - um for k in ks) + 2 * h
    Y = (dmax - dmin) * P * P
    bound = 4 * (1 + Y)
    if plant == 'P1': bound = (1 + Y) / math.log(P)
    if plant == 'P2': bound = 4 * (1 + (dmax - dmin) * P)
    worst = max(worst, sN / bound)
    if sN > bound: viol += 1

print('# R5e sibling check: j=%d h=2^-%d L=%g theta=%.2f sample=%d of %d candidate-range m (seed %d)'
      % (J_LEVEL, J_LEVEL, L, THETA, SAMPLE, ms.size, SEED))
print('# r = h P(m)^2/log P(m); cells = candidate cells of sampled m; inJ = fraction with a top sibling in J;')
print('# meanN = mean number of top siblings in N_j(J) (3 cells)')
print('%-14s %8s %8s %8s' % ('r bin', 'cells', 'inJ', 'meanN'))
for i in range(len(bins) - 1):
    c, a, s = stat[i]
    lab = '[%g,%g)' % (bins[i], bins[i + 1]) if bins[i + 1] < 1e17 else '[%g,inf)' % bins[i]
    print('%-14s %8d %8s %8s' % (lab, c, ('%.3f' % (a / c)) if c else '-', ('%.3f' % (s / c)) if c else '-'))
print('m with cells %d; cells %d; Lambda-weighted fraction of cells with a top sibling in J: %.3f' % (nm, ncells_tot, inJ_tot / ncells_tot))
print('C1 per-m bound: violations %d of %d, worst lhs/bound %.4f' % (viol, nm, worst))
print('cells with P^2 d_m > 1: fraction %.3f;  cells with P^2 d_m <= 1: %d, fraction with a top sibling in N_j: %.4f'
      % (anc_cells / ncells_tot, own_cells, own_haz / max(own_cells, 1)))
print('C2 per-m total for P^2 d_m <= 1: max %d (bound 14), violations %d' % (own_max, own_viol))
print('# Dickman transfer: x, alpha, fraction of squarefree m with phi(m) in (x/2,x] and P(m) > x^alpha, log(1/alpha)')
phis = phi[ms]; lp = lpf[ms]
for x in [2 ** 18, 2 ** 21]:
    sel = (phis > x // 2) & (phis <= x)
    for al in [0.55, 0.6, 0.7, 0.8, 0.9]:
        fr = np.count_nonzero(sel & (lp > x ** al)) / np.count_nonzero(sel)
        print('%8d %.2f %.4f %.4f' % (x, al, fr, math.log(1 / al)))
if plant:
    bad = own_viol if plant == 'P3' else viol
    print('PLANT %s %s' % (plant, 'caught' if bad > 0 else 'MISSED'))
else:
    print('SIBCHECK PASS' if viol == 0 and own_viol == 0 and nm > 1000 and own_cells > 1000 else 'SIBCHECK FAIL')
