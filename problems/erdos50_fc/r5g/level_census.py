"""R5g EVIDENCE (floats) + exact structural checks: how often an own-dominated-looking candidate pair (P(m)^2 d_J <= 1,
R5e/R5f's set S_j(1)) has a LOWER-level ancestor comb whose smooth density exceeds the own spike (R5G.md section 3).
Usage (from problems/erdos50_fc): python3 -I r5g/level_census.py [--plant P1|P2|P3|P4]     (numpy, sympy; ~1 min, < 2 GB)

Setting (R5D.md section 2, R5E.md section 0, R5F.md): level j, h = 2^-j, L = 1, theta read from r5d/constants_r5d.out.
Candidate pair (m, J): m squarefree, J = [kh, (k+1)h), d_J = kh - u_m in [2h, h^theta], l_m(d_J) in [L, 2L),
l_m(d) = e^-gamma/(phi(m) d log^2(1/d)). EVERY candidate m (phi(m) <= X0) is listed (census, no sampling); its cells are
counted exactly from the endpoints of D_m (no per-cell loop), so all fractions below are over candidate PAIRS.
For a prime q | m, q < P(m), the level-q ratio (the HEURISTIC smooth density of the deviation-at-q mass over L,
R5G.md section 3) is
    r_q(m) = e^-gamma q / (L phi(m_<q) log^2 q (q u_{m>=q})^2),   m_<q = prod of primes of m below q,
            u_{m>=q} = sum of a_p over primes p | m, p >= q.
It does not depend on d. r_P (the top level) is the R5e/R5f quantity, up to the factor (log(1/d)/log P)^2.
Reported per level: pairs, the S_j(1) fraction, and among S_j(1) pairs the fractions with max_{q<P} r_q > 1 and > 5,
and which level (2nd, 3rd, ... largest prime) attains the max.

Checks (LEVCHECK PASS only if all hold):
  C1 factorisations: for a deterministic subsample of 3000 candidates per level the prime set, phi and the full ratio
     vector are recomputed with sympy.factorint (independent of the sieve) and must be EQUAL as sets of
     (m, q, round(r_q, 9)) triples.
  C2 cell counts: for a deterministic subsample of 2000 candidates per level the cells are enumerated one by one
     (loop over k, testing d_J in [2h, h^theta], l_m(d_J) in [L, 2L) and P^2 d_J <= 1 directly from the definition)
     and the SET of (m, k) pairs must equal the set implied by the endpoint count.
     C1 also compares the rank of the prime attaining max r_q (when > 1), recomputed from the sympy factorisation.
  C3 consistency of two sieves: for every candidate m, r_P(m) computed from the prime walk's phi(m/P) equals
     P(P-1) d (log(1/d)/log P)^2 (l_m(d)/L)/(P a_P)^2 computed from the sieve's phi(m) (relative error < 1e-9). The
     identity is algebraic (d cancels), so C3 checks only that the walk and the phi sieve agree on every candidate.
Plants (each must be caught):
  P1 the sieve's smallest-prime-factor table is corrupted at one candidate m per level (its smallest prime is
     dropped); C1 must flag exactly that m (set equality, at every level).
  P2 the endpoint cell count uses floor where the definition needs ceil (off by one at the left end); C2 must fail.
  P3 r_q is computed with u_{m>q} in place of u_{m>=q}; C1 must fail (sympy side keeps the definition).
  P4 the sieve's phi of one candidate is increased by 1 (on the C3 side only); C3 must fail.
BLIND for C2: the brute force reuses the sieve's phi and the code's d_b (as a loop bound), so an error in phi or a
d_b too small by more than h would not show in C2 (phi is covered by C1 on its subsample and C3 on every m).
Floats: u in float64 (ulp ~ 1e-16 << h); a cell edge within rounding of kh - u_m can be miscounted. BLIND there."""
import sys, math
import numpy as np
import sympy

plant = sys.argv[sys.argv.index('--plant') + 1] if '--plant' in sys.argv else None
K5d = {}
for ln in open('r5d/constants_r5d.out'):
    if ln.startswith('#') or not ln.strip(): continue
    k_, v_ = ln.split(None, 1); K5d[k_] = v_.strip()
THETA = float(K5d['theta_prov'])
LEVELS = [20, 24, 28, 32]; L = 1.0
EG = math.exp(-0.57721566490153286)

def ell(phim, d):
    return EG / (phim * d * math.log(1 / d) ** 2)

def dsolve(phim, target):
    """d with l_m(d) = target (l_m is decreasing on d < e^-2); bisection in log d."""
    lo, hi = math.log(1e-30), -2.0
    for _ in range(200):
        mid = 0.5 * (lo + hi)
        if ell(phim, math.exp(mid)) > target: lo = mid
        else: hi = mid
    return math.exp(hi)

def a_of(p):
    return -math.log1p(-1.0 / p)

def ratios_from_primes(ps, plant3=False):
    """ps ascending primes of m. Returns {q: r_q} for q < P(m)."""
    out = {}; phipre = 1; upre = 0.0; um = sum(a_of(p) for p in ps)
    for i, q in enumerate(ps[:-1]):
        ug = um - upre if not plant3 else um - upre - a_of(q)
        out[q] = EG * q / (L * phipre * math.log(q) ** 2 * (q * ug) ** 2)
        phipre *= q - 1; upre += a_of(q)
    return out

allok = True; plant_flag = {}
print('# R5g level census: j, L = 1, theta = %.2f; fractions are over candidate pairs (m, J)' % THETA)
for J in LEVELS:
    h = 2.0 ** -J; hth = h ** THETA
    X0 = EG / (L * 2 * h * math.log(1 / (2 * h)) ** 2)   # candidate needs l_m(2h) >= L
    N = int(7 * X0) + 10
    sv = np.ones(N + 1, bool); sv[:2] = False
    for p in range(2, int(N ** 0.5) + 1):
        if sv[p]: sv[p * p::p] = False
    primes = np.nonzero(sv)[0]
    prim, ratio_ = 1, 1.0
    for q in primes:                                  # m/phi(m) < 7 for squarefree m <= N (primorial bound)
        if prim * int(q) > N: break
        prim *= int(q); ratio_ *= q / (q - 1)
    assert ratio_ < 7, ratio_
    spf = np.zeros(N + 1, np.int64); phi = np.arange(N + 1, dtype=np.int64)
    sqf = np.ones(N + 1, bool); sqf[0] = False; u = np.zeros(N + 1); P = np.ones(N + 1, np.int64)
    for p in primes[::-1]:
        spf[p::p] = p                                 # descending order leaves the smallest prime last
    for p in primes:
        phi[p::p] -= phi[p::p] // p; u[p::p] += a_of(int(p)); P[p::p] = p
        if p * p <= N: sqf[p * p::p * p] = False
    cand = np.nonzero(sqf & (phi <= X0) & (np.arange(N + 1) >= 1))[0]
    cand = cand[cand > 1]
    plant_m = None
    if plant == 'P1':                                 # corrupt the spf of one candidate with >= 3 primes
        for m in cand[len(cand) // 2:]:
            if len(sympy.factorint(int(m))) >= 3: plant_m = int(m); break
        spf[plant_m] = sorted(sympy.factorint(plant_m))[1]   # walk now starts at the 2nd prime: smallest dropped from the front
    # D_m endpoints and cell counts (vectorised bisection on log d)
    ph = phi[cand].astype(np.float64)
    def dvec(target):
        lo = np.full(len(cand), math.log(1e-30)); hi = np.full(len(cand), -2.0)
        for _ in range(80):
            mid = 0.5 * (lo + hi); dd = np.exp(mid)
            big = EG / (ph * dd * np.log(1 / dd) ** 2) > target
            lo = np.where(big, mid, lo); hi = np.where(big, hi, mid)
        return np.exp(hi)
    da = dvec(2 * L); db = dvec(L)
    lo_ = np.maximum(da, 2 * h); hi_ = np.minimum(db, hth)
    um = u[cand]; Pm = P[cand].astype(np.float64)
    fl = np.floor if plant == 'P2' else np.ceil
    kmin = fl((um + lo_) / h); kmax = np.floor((um + hi_) / h)
    ncell = np.maximum(kmax - kmin + 1, 0)
    hi1 = np.minimum(hi_, 1.0 / Pm ** 2)
    kmax1 = np.floor((um + hi1) / h)
    nown = np.maximum(np.minimum(kmax1, kmax) - kmin + 1, 0)
    keep = ncell > 0
    cand, ncell, nown, da, db, um, Pm, lo_ = cand[keep], ncell[keep], nown[keep], da[keep], db[keep], um[keep], Pm[keep], lo_[keep]
    kmin = kmin[keep]; kmax = kmax[keep]; kmax1 = kmax1[keep]
    # level ratios, vectorised over the prime steps (ascending primes via spf)
    rem = cand.copy(); phipre = np.ones(len(cand)); upre = np.zeros(len(cand))
    rmax = np.zeros(len(cand)); arg = np.zeros(len(cand), np.int64)   # arg = rank from the top (2 = 2nd largest)
    omega = np.zeros(len(cand), np.int64)
    tmp = cand.copy()
    while True:
        act = tmp > 1
        if not act.any(): break
        q = spf[np.where(act, tmp, 1)]; q = np.where(act, q, 1)
        omega += act; tmp = np.where(act, tmp // np.maximum(q, 1), tmp)
    step = np.zeros(len(cand), np.int64)
    ratio_tab = {}
    while True:
        q = spf[rem]; act = (rem > 1) & (rem != q)    # q < P(m) iff rem is not itself prime
        if not act.any(): break
        qf = q.astype(np.float64)
        aq = -np.log1p(-1.0 / np.where(act, qf, 2.0))
        ug = um - upre if plant != 'P3' else um - upre - aq
        with np.errstate(divide='ignore', invalid='ignore'):
            r = np.where(act, EG * qf / (L * phipre * np.log(np.where(act, qf, 2.0)) ** 2 * (qf * ug) ** 2), 0.0)
        rank = omega - step                           # 1 = largest prime, 2 = 2nd largest, ...
        better = act & (r > rmax)
        rmax = np.where(better, r, rmax); arg = np.where(better, rank, arg)
        ratio_tab_step = (np.nonzero(act)[0], q[act].copy(), r[act].copy())
        ratio_tab.setdefault('steps', []).append(ratio_tab_step)
        phipre = np.where(act, phipre * (qf - 1), phipre); upre = np.where(act, upre + aq, upre)
        rem = np.where(act, rem // np.where(act, q, 1), rem); step += act
    # top-level ratio r_P (q = P) for check C3
    aP = -np.log1p(-1.0 / Pm)
    rP = EG * Pm / (L * phipre * np.log(Pm) ** 2 * (Pm * aP) ** 2)       # phipre = phi(m/P), u_{m>=P} = a_P
    dd = lo_
    phic = phi[cand].astype(np.float64)
    if plant == 'P4':                                 # corrupt phi of one candidate (sieve side only)
        phic[len(cand) // 2] += 1
    rP2 = Pm * (Pm - 1) * dd * (np.log(1 / dd) / np.log(Pm)) ** 2 * (EG / (phic * dd * np.log(1 / dd) ** 2)) / L / (Pm * aP) ** 2
    c3 = float(np.max(np.abs(rP / rP2 - 1)))
    ok3 = c3 < 1e-9
    # C1: sympy recomputation on a deterministic subsample (sets of triples)
    rng = np.random.default_rng(20261127 + J)
    sub = set(rng.choice(len(cand), size=min(3000, len(cand)), replace=False).tolist())
    if plant == 'P1':
        sub.add(int(np.nonzero(cand == plant_m)[0][0]))
    code = set()
    for idx_arr, qs, rs in ratio_tab['steps']:
        for i, qq, rr in zip(idx_arr.tolist(), qs.tolist(), rs.tolist()):
            if i in sub: code.add((int(cand[i]), int(qq), round(rr, 9)))
    ref = set()
    for i in sub:
        m = int(cand[i]); ps = sorted(sympy.factorint(m))
        for qq, rr in ratios_from_primes(ps).items():
            ref.add((m, int(qq), round(rr, 9)))
    for i in sub:                                     # argmax rank (2 = 2nd largest prime) of r_q, for r_max > 1
        if rmax[i] > 1: code.add((int(cand[i]), 'rank', int(arg[i])))
        m = int(cand[i]); ps = sorted(sympy.factorint(m)); rr = ratios_from_primes(ps)
        if rr and max(rr.values()) > 1:
            qbest = max(rr, key=rr.get); ref.add((m, 'rank', len(ps) - ps.index(qbest)))
    bad1 = {t[0] for t in code ^ ref}
    ok1 = not bad1
    if plant == 'P1':
        plant_flag[J] = (bad1 == {plant_m})
    # C2: brute-force cells on a deterministic subsample (set of (m, k, own) triples)
    sub2 = rng.choice(len(cand), size=min(2000, len(cand)), replace=False)
    got, want = set(), set()
    for i in sub2.tolist():
        m = int(cand[i]); pm = float(phi[m]); Pq = float(Pm[i])
        for k in range(int(kmin[i]), int(kmax[i]) + 1):
            got.add((m, k, k <= kmax1[i]))
        k0 = int(math.floor((um[i] + 2 * h) / h)) - 1
        k = k0
        while k * h - um[i] <= hth + h:
            dJ = k * h - um[i]
            if 2 * h <= dJ <= hth and L <= ell(pm, dJ) < 2 * L:
                want.add((m, k, Pq * Pq * dJ <= 1))
            k += 1
            if dJ > db[i] + h: break
    ok2 = (got == want)
    # report
    pairs = float(ncell.sum()); s1 = float(nown.sum())
    own = nown > 0
    def frac(mask):
        return float(nown[mask].sum()) / s1 if s1 else float('nan')
    print('## j=%d h=2^-%d X0=%d candidates m=%d pairs=%d' % (J, J, int(X0), len(cand), int(pairs)))
    print('S_j(1) pairs %d (fraction %.4f of pairs)' % (int(s1), s1 / pairs))
    print('among S_j(1) pairs: max_{q<P} r_q > 1: %.4f   > 5: %.4f   omega(m)=1 (no lower level): %.4f'
          % (frac(rmax > 1), frac(rmax > 5), frac(omega == 1)))
    for rk in range(2, 6):
        print('  argmax at the %d-th largest prime (r > 1): %.4f' % (rk, frac((rmax > 1) & (arg == rk))))
    print('  argmax at the >= 6-th largest prime (r > 1): %.4f' % frac((rmax > 1) & (arg >= 6)))
    print('C1 sympy triples equal: %s (subsample %d, ranks compared %d, mismatching m %d);  C2 cell sets equal: %s (%d vs %d);  C3 top-level identity max rel err %.1e'
          % (ok1, len(sub), sum(1 for x in ref if x[1] == 'rank'), len(bad1), ok2, len(got), len(want), c3))
    allok &= ok1 and ok2 and ok3
if plant is None:
    print('LEVCHECK PASS' if allok else 'LEVCHECK FAIL')
elif plant == 'P1':
    print('PLANT P1 caught' if all(plant_flag.get(J) for J in LEVELS) else 'PLANT P1 MISSED')
else:
    print('PLANT %s caught' % plant if not allok else 'PLANT %s MISSED' % plant)
