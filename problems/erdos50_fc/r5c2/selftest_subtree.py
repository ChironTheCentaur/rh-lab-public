"""Planted self-test for subtree.py (sets and dicts, never sizes). Usage: python3 -I selftest_subtree.py R5B_DIR

Synthetic EXACT measures (Fraction CDF on 2^8 cells, lattice 2^-12, 'mink' kind so lo = hi): seeded random binary
cascades with occasional strong splits. An independent brute-force implementation below (pure Python, Fractions, no
code shared with deepbal.py or subtree.py) recomputes from the definitions in subtree.py's docstring:
goodness, alive, per-root counts, the growth verdicts, the banded hazard and rho. The production functions must agree
exactly (dict / set equality). Then four planted bugs must each change the output:
  P1 per-root mapping one level off;  P2 band by rounding instead of floor;  P3 hazard counts child 2k twice (no 2k+1);
  P4 certified verdict tested with the NOT-REFUTED inequality (c, p swapped)."""
import sys, math, random, importlib.util
from fractions import Fraction
import numpy as np

HERE = __file__.rsplit('/', 1)[0] or '.'
spec = importlib.util.spec_from_file_location('subtree', HERE + '/subtree.py')
ST = importlib.util.module_from_spec(spec); spec.loader.exec_module(ST)
A = ST.DB.load_analyse(sys.argv[1])
D, J0 = 12, 4; NC = 1 << (D - J0)

def make_run(seed, K=37):
    rng = random.Random(seed); w = [Fraction(1)]
    for _ in range(D - J0):
        nw = []
        for x in w:
            r = Fraction(rng.choice([3, 7, 9, 10, 11, 13, 17]) if rng.random() < 0.15 else rng.randint(9, 11), 20)
            nw += [x * r, x * (1 - r)]
        w = nw
    i0 = K << (D - J0); cdf = [Fraction(0)]
    for x in w: cdf.append(cdf[-1] + x)
    return {'kind': 'mink', 'i0': i0, 'top': i0 + NC, 'D': D, 'cdf': cdf}

# ---------------- brute force (independent) ----------------
def mass(r, lev, k):  # level-lev node k of the window
    s = 1 << (D - lev); return r['cdf'][(k + 1) * s] - r['cdf'][k * s]
def dens(r, lev, k): return mass(r, lev, k) * (1 << lev)
def lg(x): return math.log(x.numerator) - math.log(x.denominator)
def bf_good(r, lev, M, tau):
    n = NC >> (D - lev); out = []
    for k in range(n):
        if k == 0 or k == n - 1: out.append(False); continue
        dI = lg(dens(r, lev, k)); ok = True
        for kk in range((k - 1) << M, (k + 2) << M):
            if abs(lg(dens(r, lev + M, kk)) - dI) >= tau: ok = False; break
        out.append(ok)
    return out
def bf_alive(r, js, je, M, tau):
    res = []; prev = None
    for lev in range(js, je + 1):
        g = bf_good(r, lev, M, tau(lev) if callable(tau) else tau)
        al = g if prev is None else [g[k] and prev[k // 2] for k in range(len(g))]
        res.append((g, al)); prev = al
    return res
def bf_band(x):  # exact floor(log2 x) for a positive Fraction
    b = 0
    while Fraction(2) ** b > x: b -= 1
    while Fraction(2) ** (b + 1) <= x: b += 1
    return b
def bf_all(runs, js, je, M, tau):
    rows, haz, rho = {}, {}, {}
    for ri, r in enumerate(runs):
        al = bf_alive(r, js, je, M, tau); nroot = len(al[0][0])
        for root in range(nroot):
            c = [sum(1 for k, a in enumerate(al[i][1]) if a and (k >> i) == root) for i in range(je - js + 1)]
            rows[(ri, root)] = (c, list(c))
        for i, lev in enumerate(range(js, je + 1)):
            n = len(al[i][0])
            for bb in ST.BANDS:
                e = rho.setdefault((lev, bb), [0, 0, 0])
                for k in range(1, n - 1):
                    hit = bf_band(dens(r, lev, k)) == bb; e[0] += hit; e[1] += hit; e[2] += 1
            if lev == je: continue
            for k in range(n):
                if not al[i][1][k]: continue
                e = haz.setdefault((lev, bf_band(dens(r, lev, k))), [0, 0, 0]); e[0] += 1
                gch = al[i + 1][0][2 * k] + al[i + 1][0][2 * k + 1]; e[1] += gch; e[2] += gch
    ver = {}
    for g in ST.GROWTH:
        ok = sorted(key for key, (c, p) in rows.items() if c[0] > 0 and all(c[i + 1] >= g * c[i] for i in range(len(c) - 1)))
        ver[g] = (ok, list(ok))
    return rows, ver, haz, rho

# ---------------- production ----------------
def prod_all(runs, js, je, M, tau):
    t = tau if callable(tau) else (lambda j: tau)
    rows = ST.root_table(A, runs, js, je, M, t); ver = ST.root_verdicts(rows); haz, rho = ST.banded(A, runs, js, je, M, t)
    return rows, ver, haz, rho

runs = [make_run(s) for s in (1, 2, 3)]
TN = lambda t: '3/sqrt(j)' if callable(t) else '%.1f' % t
SCHED = lambda j: 3 / j ** 0.5   # level-dependent tau (production uses 1.5/sqrt(j) at j ~ 20; 3/sqrt(j) is ~1 here)
cases = [(js, 10 - M, M, tau) for js in (6, 7) for M in (0, 1, 2) for tau in (0.3, 0.7)]
cases += [(6, 12 - M, M, tau) for M in (3, 4) for tau in (0.7, SCHED)]
cases += [(7, 10 - M, M, SCHED) for M in (0, 1, 2)]
fails = 0; nontriv = 0
truth = {}
for js, je, M, tau in cases:
    bf = bf_all(runs, js, je, M, tau); pr = prod_all(runs, js, je, M, tau); truth[(js, je, M, tau)] = bf
    names = ('rows', 'verdicts', 'hazard', 'rho')
    for nm, x, y in zip(names, bf, pr):
        if nm == 'verdicts':
            x = {g: (list(map(tuple, a)), list(map(tuple, b))) for g, (a, b) in x.items()}
            y = {g: (list(map(tuple, a)), list(map(tuple, b))) for g, (a, b) in y.items()}
        if x != y: fails += 1; print('FAIL honest', nm, js, M, TN(tau))
    nontriv += sum(1 for c, p in bf[0].values() if c[-1] > 0) > 0 and len(bf[1][1.0][0]) > 0
    print('case js=%d je=%d M=%d tau=%s: roots alive at end %d, certified g=1 roots %d, g=1.5 roots %d, hazard keys %d'
          % (js, je, M, TN(tau), sum(1 for c, p in bf[0].values() if c[-1] > 0), len(bf[1][1.0][0]), len(bf[1][1.5][0]), len(bf[2])))
if nontriv < 3: fails += 1; print('FAIL: self-test measures too degenerate (need nonempty verdict sets)')

# ---------------- plants ----------------
orig = {k: getattr(ST, k) for k in ('per_root_counts', 'band_of', 'banded', 'root_verdicts')}
def p1(A_, r, js, je, M, tau, mode):
    ms = ST.DB.alive_masks(A_, r, js, je, M, tau, mode); nroot = ms[0][1].size
    return [np.bincount(np.flatnonzero(al) >> (i + 1), minlength=nroot)[:nroot] for i, (g, al) in enumerate(ms)]
def p2(lo, hi):
    bl = np.round(lo / ST.LN2); bh = np.round(hi / ST.LN2); ok = np.isfinite(bl) & (bl == bh); return np.where(ok, bl, np.nan)
src = open(HERE + '/subtree.py').read()
def p3_install():
    g = dict(vars(ST)); code = src[src.index('def banded'):src.index('def main')].replace(
        'ch = np.concatenate([2 * sel, 2 * sel + 1])', 'ch = np.concatenate([2 * sel, 2 * sel])')
    assert code != src[src.index('def banded'):src.index('def main')], 'plant P3 did not apply'
    exec(code, g); return g['banded']
def p4(rows):
    out = {}
    for g in ST.GROWTH:
        cert = sorted(key for key, (c, p) in rows.items() if p[-1] > 0 and all(p[i + 1] >= g * c[i] for i in range(len(c) - 1)))
        out[g] = (cert, cert)
    return out
# P4 is invisible on exact data (c == p); plant it against a widened copy: poss counts +1 at the start level.
plants = {'P1 root off by one': ('per_root_counts', p1), 'P2 band rounding': ('band_of', p2),
          'P3 child 2k twice': ('banded', p3_install()), 'P4 verdict swapped': ('root_verdicts', p4)}
for name, (attr, fn) in plants.items():
    setattr(ST, attr, fn); caught = []
    for js, je, M, tau in cases:
        bf = truth[(js, je, M, tau)]
        try:
            pr = prod_all(runs, js, je, M, tau)
            if name.startswith('P4'):   # widen: possible counts one larger at level js for every root
                rows = {k: (c, [p[0] + 1] + p[1:]) for k, (c, p) in pr[0].items()}
                good_v = orig['root_verdicts'](rows); bad_v = fn(rows)
                caught.append(good_v != bad_v); continue
            caught.append(any(x != y for x, y in zip((bf[0], bf[2], bf[3]), (pr[0], pr[2], pr[3]))))
        except Exception as e:
            caught.append(True)
    setattr(ST, attr, orig[attr])
    print('plant', name, 'caught in %d of %d cases' % (sum(caught), len(caught)))
    if not any(caught): fails += 1; print('FAIL plant not caught:', name)
print('SELFTEST', 'PASS' if fails == 0 else 'FAIL (%d)' % fails)
