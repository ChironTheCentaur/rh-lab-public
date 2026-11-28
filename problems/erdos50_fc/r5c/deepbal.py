"""R5c deep-balance survival test (EVIDENCE, not a result).

The exact criterion (R5C_LEMMAS.md Lemma D): F'(x) = L in (0, inf) iff for every fixed M >= 0, every level-(j+M)
dyadic J inside N_j(x) (the level-j dyadic node of x and its two neighbours) has log(mu(J)/|J|) -> log L as j -> inf.
R5b's steering test looked only at depth 0 (three nodes compared with the parent). Here a level-j node I is
(M, tau)-GOOD iff every one of the 3*2^M level-(j+M) dyadic intervals inside N_j(I) has |log dens(J) - log dens(I)|
< tau, and ALIVE iff good and its parent is alive (the start level counts goodness only).

Certified-alive = good for every value inside the enclosures (lower bound on the true count); possibly-alive = the
pairwise condition is satisfiable inside the enclosures (upper bound). Same three kinds as R5b (analyse.py):
phi (law of U = -log X), mix = (phi + Lebesgue)/2 (planted positive control, 0 < f' < inf a.e.), mink (Minkowski ?,
negative control, no finite positive derivative anywhere). Nodes whose neighbourhood leaves the window are dead.

Usage: python3 -I deepbal.py R5B_DIR OUT.json RUNPREFIX... [--mink K...]
  R5B_DIR = problems/erdos50_fc/numerics/r5b (for analyse.py); RUNPREFIX = r5b/prod/wNNNNN (no extension)."""
import sys, json, math, importlib.util
import numpy as np

SLACK = 1e-9  # absolute, in log-density units: covers float rounding of the logs (|log| < 40, ~1e-14 each)

def load_analyse(d):
    spec = importlib.util.spec_from_file_location('analyse', d + '/analyse.py')
    m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m); return m

def level_logdens(A, r, lev):
    D = r['D']; size = 1 << (D - lev); n = (r['top'] - r['i0']) // size
    a = r['i0'] + np.arange(n) * size
    lo, hi = A.logbounds_vec(r, a, a + size)
    return lo + lev * math.log(2), hi + lev * math.log(2)

def good(A, r, lev, M, tau, mode):
    Ilo, Ihi = level_logdens(A, r, lev); n = Ilo.size
    flo, fhi = level_logdens(A, r, lev + M)
    k = 1 << M; flo, fhi = flo[:n * k].reshape(n, k), fhi[:n * k].reshape(n, k)
    bmaxhi, bminlo = fhi.max(1), flo.min(1)           # per node: extreme descendant bounds
    bmaxlo, bminhi = flo.max(1), fhi.min(1)
    def nb(x, op):  # combine node with both neighbours; edges -> nan (dead)
        y = np.full(n, np.nan); y[1:-1] = op(op(x[:-2], x[1:-1]), x[2:]); return y
    with np.errstate(invalid='ignore'):
        if mode == 'cert':
            up = nb(bmaxhi, np.maximum) - Ilo; dn = Ihi - nb(bminlo, np.minimum)
        else:
            up = nb(bmaxlo, np.maximum) - Ihi; dn = Ilo - nb(bminhi, np.minimum)
        sl = -SLACK if mode == 'cert' else SLACK       # outward: cert stricter, poss looser, by SLACK in log units
        g = (up < tau + sl) & (dn < tau + sl)
    return np.where(np.isnan(up) | np.isnan(dn), False, g)

def alive_masks(A, r, js, je, M, tau, mode):
    """alive arrays per level js..je for one run: alive_j = good_j & (parent alive); the start level counts goodness."""
    out = []; alive = None
    for lev in range(js, je + 1):
        g = good(A, r, lev, M, tau(lev), mode)
        alive = g if alive is None else g & np.repeat(alive, 2)   # node k's parent is k // 2
        out.append((g, alive))
    return out

def survival(A, runs, js, je, M, tau, mode):
    """totals per level, good fraction per level, and per start-level root the alive count at level je
    (root of node k at level je is k >> (je - js)): returns (tot, goodfrac, roots_alive_end, best_root_end)."""
    tot = np.zeros(je - js + 1, int); ngood = np.zeros(je - js + 1, int); nn = np.zeros(je - js + 1, int)
    roots_alive, best = 0, 0
    for r in runs:
        ms = alive_masks(A, r, js, je, M, tau, mode)
        for i, (g, alive) in enumerate(ms):
            tot[i] += int(alive.sum()); ngood[i] += int(g.sum()); nn[i] += g.size
        per_root = np.bincount(np.flatnonzero(ms[-1][1]) >> (je - js), minlength=ms[0][1].size)
        roots_alive += int((per_root > 0).sum()); best = max(best, int(per_root.max()) if per_root.size else 0)
    return tot.tolist(), (ngood / np.maximum(nn, 1)).round(4).tolist(), roots_alive, best

if __name__ == '__main__':
    r5b, out = sys.argv[1], sys.argv[2]; args = sys.argv[3:]; mk = []
    if '--mink' in args:
        i = args.index('--mink'); mk = [int(x) for x in args[i + 1:]]; args = args[:i]
    A = load_analyse(r5b)
    runs = [A.load_run(p) for p in args]; D, J0 = runs[0]['D'], runs[0]['J0']
    kinds = {'phi': runs,
             'mix': [{'kind': 'mix', 'base': r, 'i0': r['i0'], 'top': r['top'], 'D': D} for r in runs],
             'mink': [A.mink_run(K, J0, D - 2) for K in mk]}
    taus = {'1/sqrt(j)': lambda j: 1 / math.sqrt(j), '1.5/sqrt(j)': lambda j: 1.5 / math.sqrt(j), '4/j': lambda j: 4 / j,
            '0.5': lambda j: 0.5, '1.0': lambda j: 1.0}
    res = {}
    for M, tn, js0 in [(M, tn, js0) for js0 in (J0 + 2, J0 + 4) for M in (0, 1, 2, 3) for tn in taus]:
        tf = taus[tn]
        if True:
            for kind, rr in kinds.items():
                if not rr: continue
                js = js0; je = min(rr[0]['D'] - 6, 26) - M
                c, fc, rc, bc = survival(A, rr, js, je, M, tf, 'cert'); p, fp, rp, bp = survival(A, rr, js, je, M, tf, 'poss')
                key = f'M={M} tau={tn} js={js} {kind}'
                res[key] = {'jstart': js, 'alive_cert': c, 'alive_poss': p, 'goodfrac_cert': fc, 'goodfrac_poss': fp,
                            'roots_with_alive_at_end_cert': rc, 'roots_with_alive_at_end_poss': rp,
                            'best_root_alive_at_end_cert': bc, 'best_root_alive_at_end_poss': bp}
                print(f'{key:36s} j={js}..{je}  cert {c}  poss {p}  roots alive at end [cert, poss] [{rc}, {rp}]  best root [{bc}, {bp}]  goodfrac [cert, poss] {list(zip(fc, fp))}', flush=True)
    json.dump({'runs': sorted(p.rsplit('/', 1)[-1] for p in args), 'mink_K': mk, 'res': res}, open(out, 'w'), indent=1)
