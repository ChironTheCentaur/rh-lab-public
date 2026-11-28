"""R5f EVIDENCE (floats) + exact structural checks: the full census of close unrelated heavy pairs next to
own-spike candidate cells, at small levels j, by class (top siblings, other single-prime replacements, cousins).
Usage (from problems/erdos50_fc): python3 -I r5f/pair_census.py [--plant P1|P2|P3|P4]     (numpy; ~10 s, < 1 GB)

Setting (R5D.md sections 2-4, R5E.md section 0-1, R5F.md): level j, h = 2^-j, L = 1, theta read from
r5d/constants_r5d.out. Candidate pair (m, J): m squarefree, J = [kh, (k+1)h), d = kh - u_m in [2h, h^theta],
l_m(d) = e^-gamma/(phi(m) d log^2(1/d)) in [L, 2L). Heavy atom (Lemma K, M = 0, tau = 1, K = 1): squarefree m' with
phi(m') <= X' = Pi(1, y)/(L h), y = 1/h (every such m' is y-smooth here, m' < 7 X' < y). For EVERY candidate pair
(census, no sampling) the script lists every heavy m' != m with u_m' in N_j(J) = [kh - h, kh + 2h], drops the
prefix-related ones, and classifies the rest by g = gcd(m, m'), b = m/g, b' = m'/g.

Checks (RF5CHECK PASS only if all hold, at every level):
  C1 (Lemma R, PROVED for beta_j < 1/2): every hit with b' prime has b a TOP SEGMENT of m (every prime of g below
     every prime of b). The single-prime hits are found twice, (a) from the atom census and (b) by scanning the
     p'-window of EVERY divisor b != 1 of m (2^omega(m) - 1 windows) against a prime table; the two SETS must be
     equal, and (b) must find no non-top b.
  C2 (Proposition R, per m): sum over m's cells of single-prime hits <= 4 omega(m) (1 + 2.5 P(m)^2 d_m).
  C3 (Lemma E(iii) and Lemma R', PROVED): every unrelated hit has b != 1, b' != 1, delta b' phi(b) >= 1 and
     phi(g) <= 2 beta_j b',  beta_j = e^-gamma/(L theta^2 j^2 log^2 2).
Plants (each must be caught):
  P1 three phantom primes are put into scan (b)'s table, at u_b + d_J + h/2 for a non-top b of three shapes
     ({q_min}, {q_min, q_2}, {P, q_min}); caught iff the set of (m, b) that C1 flags equals the planted set.
     Caught at EVERY level required.
  P2 C3's constant 2 beta_j shrunk to beta_j/8 (must produce a violation on real data at some level).
  P3 C2's bound shrunk to omega(m) (no factor 4, no window term) (must produce a violation on real data at some
     level). P2 and P3 test that C3 and C2 are evaluated on live hits; they cannot test C1 (Lemma R), which P1 does.
  P4 Lemma E(iii)'s threshold delta b' phi(b) >= 1 raised to 3 (must produce a violation at EVERY level).
Completeness of the atom list: every squarefree m' with phi(m') <= X' has m' < 7 X', because m'/phi(m') <= the
product of p/(p-1) over the first k primes, where k is the largest with primorial(k) <= 7 X'; asserted < 7.
Floats: u in float64 (ulp ~ 1e-16 << h); an atom within rounding of a window edge can be misassigned. BLIND there."""
import sys, math
import numpy as np

plant = sys.argv[sys.argv.index('--plant') + 1] if '--plant' in sys.argv else None
K5d = {}
for ln in open('r5d/constants_r5d.out'):
    if ln.startswith('#') or not ln.strip(): continue
    k_, v_ = ln.split(None, 1); K5d[k_] = v_.strip()
THETA = float(K5d['theta_prov']); CK = float(K5d['cK_sqf'])
LEVELS = [18, 20, 22, 24]; L = 1.0
EG = math.exp(-0.57721566490153286)

def ell(phim, d):
    return EG / (phim * d * math.log(1 / d) ** 2)

def dbound(phim, target):
    lo, hi = math.log(1e-30), -2.0
    for _ in range(200):
        mid = 0.5 * (lo + hi)
        if ell(phim, math.exp(mid)) > target: lo = mid
        else: hi = mid
    return math.exp(hi)

allok = True; plant_hit = []
for J_LEVEL in LEVELS:
    h = 2.0 ** -J_LEVEL
    beta = EG / (L * THETA ** 2 * J_LEVEL ** 2 * math.log(2) ** 2)
    y = int(round(1 / h))
    sv = np.ones(y + 1, bool); sv[:2] = False
    for p in range(2, int(y ** 0.5) + 1):
        if sv[p]: sv[p * p::p] = False
    Pi = float(np.exp(np.sum(np.log1p(-1.0 / np.nonzero(sv)[0].astype(np.float64)))))
    XP = Pi / (L * h)                              # heavy: phi(m') <= XP
    X0 = EG / (L * 2 * h * math.log(1 / (2 * h)) ** 2)   # candidate: phi(m) <= X0
    N = int(7 * XP)
    assert N < y
    pr_ = np.nonzero(sv)[0]; prim, ratio = 1, 1.0
    for q in pr_:                                  # primorial bound on m/phi(m) for squarefree m <= N
        if prim * int(q) > N: break
        prim *= int(q); ratio *= q / (q - 1)
    assert ratio < 7, ratio
    lpf = np.zeros(N + 1, np.int64); phi = np.arange(N + 1, dtype=np.int64)
    sqf = np.ones(N + 1, bool); sqf[0] = False
    u = np.zeros(N + 1, np.float64)
    primes = np.nonzero(sv[:N + 1])[0]
    for p in primes:
        phi[p::p] -= phi[p::p] // p; lpf[p::p] = p
        u[p::p] += -math.log1p(-1.0 / p)
        if p * p <= N: sqf[p * p::p * p] = False
    apr = -np.log1p(-1.0 / primes.astype(np.float64)); neg_a = -apr; plab = primes.copy()
    atoms = np.nonzero(sqf & (phi <= XP))[0]
    order = np.argsort(u[atoms], kind='stable'); at_m = atoms[order]; at_u = u[at_m]

    def factor(m):
        f = []
        while m > 1:
            p = int(lpf[m]); f.append(p); m //= p
        return f

    def is_prefix(a, b):            # a is a prefix of b
        if b % a: return False
        r = b // a
        return r == 1 or min(factor(r)) > (max(factor(a)) if a > 1 else 0)

    def top_segment(fg, fb):        # every prime of g below every prime of b
        return (not fg) or max(fg) < min(fb)

    cands = [int(m) for m in np.nonzero(sqf & (phi <= X0) & (np.arange(N + 1) >= 2))[0]]
    # P1 phantom targets: first candidate m (with cells) of each shape
    phantoms = {}
    cls = {'sib': [0, 0], 'rep': [0, 0], 'cous': [0, 0], 'cous_top': [0, 0], 'cous_g1': [0, 0]}   # [all pairs, own-dom pairs]
    npairs = 0; nown = 0; own_any = 0; all_any = 0; nm = 0
    c1_flag = set(); c2_viol = 0; c3_viol = 0; e_viol = 0; worst_r3 = 0.0; worst_c2 = 0.0
    Sa = set(); Sb = set(); rel = 0
    for m in cands:
        phim = int(phi[m]); f = factor(m); P = max(f); um = float(u[m])
        da, db = dbound(phim, 2 * L), dbound(phim, L)
        lo, hi = max(da, 2 * h), min(db, h ** THETA)
        if lo > hi: continue
        k0 = math.floor((um + lo) / h); k1 = math.floor((um + hi) / h) + 1
        ks = [k for k in range(k0, k1 + 1) if lo <= k * h - um <= hi and da < k * h - um <= db
              and L <= ell(phim, k * h - um) < 2 * L]
        if not ks: continue
        nm += 1
        dm = min(db, h ** THETA)
        fs = sorted(f)
        if plant == 'P1' and len(f) >= 3:
            for si, (shape, bset) in enumerate((('A', [fs[0]]), ('B', fs[:2]), ('C', [fs[0], P]))):
                if shape not in phantoms:
                    ub = sum(-math.log1p(-1.0 / q) for q in bset)
                    phantoms[shape] = (m, math.prod(bset), ub + (ks[0] * h - um) + h / 2)
                    i = np.searchsorted(neg_a, -phantoms[shape][2])
                    neg_a = np.insert(neg_a, i, -phantoms[shape][2]); plab = np.insert(plab, i, -1 - si)
        # (a) atom census
        rep_m = 0
        for k in ks:
            d = k * h - um; own = P * P * d <= 1
            npairs += 1; nown += own
            i0 = np.searchsorted(at_u, k * h - h, 'left'); i1 = np.searchsorted(at_u, k * h + 2 * h, 'right')
            anyhit = False
            for mp in at_m[i0:i1]:
                mp = int(mp)
                if mp == m: continue
                if is_prefix(m, mp) or is_prefix(mp, m): rel += 1; continue
                anyhit = True
                g = math.gcd(m, mp); b = m // g; bp = mp // g
                fb = factor(b); fbp = factor(bp); fg = factor(g)
                delta = float(u[mp]) - um
                if b == 1 or bp == 1 or delta * bp * int(phi[b]) < (3 if plant == 'P4' else 1) - 1e-9 or not (h * (1 - 1e-9) <= delta <= 2 * d * (1 + 1e-9)):
                    e_viol += 1
                r3 = int(phi[g]) / (2 * beta * bp)
                worst_r3 = max(worst_r3, r3)
                lim = (beta / 8) if plant == 'P2' else 2 * beta
                if int(phi[g]) > lim * bp: c3_viol += 1
                if len(fbp) == 1:
                    Sa.add((m, k, mp))
                    if b == P: cls['sib'][0] += 1; cls['sib'][1] += own
                    else: cls['rep'][0] += 1; cls['rep'][1] += own
                    rep_m += 1
                    if not top_segment(fg, fb): c1_flag.add((m, b))
                else:
                    cls['cous'][0] += 1; cls['cous'][1] += own
                    if top_segment(fg, fb): cls['cous_top'][0] += 1; cls['cous_top'][1] += own
                    if g == 1: cls['cous_g1'][0] += 1; cls['cous_g1'][1] += own
            all_any += anyhit; own_any += anyhit and own
        # (b) scan every divisor b != 1 of m
        dmin = min(k * h - um for k in ks) - h; dmax = max(k * h - um for k in ks) + 2 * h
        for mask in range(1, 1 << len(f)):
            bset = [f[i] for i in range(len(f)) if mask >> i & 1]
            ub = sum(-math.log1p(-1.0 / q) for q in bset)
            j0 = np.searchsorted(neg_a, -(ub + dmax), 'left'); j1 = np.searchsorted(neg_a, -(ub + dmin), 'right')
            for t in range(j0, j1):
                pp = int(plab[t]); ap = -float(neg_a[t])
                if pp < 0 and phantoms[('A', 'B', 'C')[-1 - pp]][0] != m: continue   # a phantom is visible to its own m only
                if pp > 0 and m % pp == 0: continue
                b = math.prod(bset); g = m // b
                hitk = [k for k in ks if (k * h - um) - h <= ap - ub <= (k * h - um) + 2 * h]
                if not hitk: continue
                if not top_segment(factor(g), sorted(bset)): c1_flag.add((m, b))
                if pp > 0:
                    for k in hitk:
                        # same window test as (a), on the atom's own float u
                        if k * h - h <= float(u[g * pp]) <= k * h + 2 * h: Sb.add((m, k, g * pp))
        bound2 = (1 if plant == 'P3' else 4 * (1 + 2.5 * P * P * dm)) * len(f)
        worst_c2 = max(worst_c2, rep_m / (4 * len(f) * (1 + 2.5 * P * P * dm)))
        if rep_m > bound2: c2_viol += 1
    planted = {(v[0], v[1]) for v in phantoms.values()}
    c1_real = c1_flag - planted
    if plant == 'P1': plant_hit.append(c1_flag == planted and len(planted) == 3)
    if plant == 'P2': plant_hit.append(c3_viol > 0)
    if plant == 'P3': plant_hit.append(c2_viol > 0)
    if plant == 'P4': plant_hit.append(e_viol > 0)
    if plant: print('plant %s at j=%d: %s' % (plant, J_LEVEL, 'caught' if plant_hit[-1] else 'not caught'))
    ok = (not c1_real and Sa == Sb and c2_viol == 0 and c3_viol == 0 and e_viol == 0 and nown > 0 and 2 * beta < 1)
    if plant is None: allok = allok and ok
    print('## j=%d h=2^-%d L=%g theta=%.2f beta_j=%.5f  X0=%.0f  heavy X\'=%.0f atoms=%d  candidate m=%d'
          % (J_LEVEL, J_LEVEL, L, THETA, beta, X0, XP, at_m.size, nm))
    print('pairs %d, own-dominated (P^2 d_J <= 1) %d (fraction %.3f); prefix-related atoms dropped %d'
          % (npairs, nown, nown / npairs, rel))
    print('%-28s %10s %10s %12s %12s' % ('class (hits in N_j)', 'all', 'own', 'per pair', 'per own pair'))
    for nmk, lab in (('sib', 'top siblings (b = P)'), ('rep', 'other single-prime'), ('cous', 'cousins omega(b\')>=2'),
                     ('cous_top', '  of which b top segment'), ('cous_g1', '  of which g = 1 (b = m)')):
        a_, o_ = cls[nmk]
        print('%-28s %10d %10d %12.4f %12.4f' % (lab, a_, o_, a_ / npairs, o_ / max(nown, 1)))
    print('pairs with >= 1 unrelated heavy atom in N_j: all %.4f, own %.4f;  Poisson model cK/j = %.4f'
          % (all_any / npairs, own_any / max(nown, 1), CK / J_LEVEL))
    print('C1 non-top single-prime b: %d (real), census sets (a)=(b): %s (%d hits)' % (len(c1_real), Sa == Sb, len(Sa)))
    print('C2 per-m Prop R: violations %d, worst ratio %.4f;  C3/E: violations %d / %d, worst phi(g)/(2 beta b\') %.4f'
          % (c2_viol, worst_c2, c3_viol, e_viol, worst_r3))
if plant:
    # P1 must be caught at every level (the scan must find a planted non-top hit wherever it is put);
    # P2, P3 shrink a bound and need one level whose real data crosses it
    caught = all(plant_hit) if plant in ('P1', 'P4') else any(plant_hit)
    print('PLANT %s %s' % (plant, 'caught' if caught else 'MISSED'))
else:
    print('RF5CHECK PASS' if allok else 'RF5CHECK FAIL')
