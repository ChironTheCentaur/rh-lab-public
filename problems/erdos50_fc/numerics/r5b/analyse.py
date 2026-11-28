"""R5b analysis: certified dyadic deviation statistics and the steering (survival) test, from enclosure runs.

A run is a dict with i0, top (lattice cells, delta = 2^-D) and a function giving, for lattice a < b in [i0, top],
an enclosure [lo, hi] of the mass of (a delta, b delta]. Three kinds share every line of the statistics below:
  'phi'  : enclose.c output (law of U = -log X, X = prod (1-1/p)^{B_p}), u-coordinates
  'mink' : Minkowski ?-measure on a dyadic x-window, exact (Fraction) CDF, lo = hi        (negative control)
  'mix'  : (phi + Lebesgue)/2 on the same window, enclosure inherited from 'phi'         (planted positive)
r(I) = mu(left half)/mu(I);  enclosure from L in [Ll, Lu], R in [Rl, Ru]:  r in [Ll/(Ll+Ru), Lu/(Lu+Rl)].
Floats: the enclosures carry an outward margin MARGIN (absolute, in mass units) for the float arithmetic here.
Usage: python3 -I analyse.py OUTDIR RUNPREFIX... [--mink K...]"""
import sys, json, math
from fractions import Fraction
import numpy as np

MARGIN = 1e-18  # absolute mass units; float ops below act on numbers <= 1e-3 with < 10 roundings

def load_run(pre):
    m = json.load(open(pre + '.json'))
    raw = np.fromfile(pre + '.bin', dtype=np.float64); n = m['nout']
    m['ol'], m['oh'] = raw[:n], raw[n:2 * n]
    m['Delta0f'] = float(m['Delta0'])
    m['epsf'] = float(m['eps']) * (1 + 1e-6)   # eps is printed to 7 significant digits: round the read-back up
    m['kind'] = 'phi'; return m

def phi_bounds_vec(r, a, b):
    """vectorised: a, b integer arrays of lattice cells. Returns (lo, hi) arrays."""
    n0, sc, ol, oh = r['n0'], r['sc'], r['ol'], r['oh']
    hi = ol[b - n0] - oh[a - sc - n0] + r['Delta0f'] + r['epsf'] + MARGIN
    lo = oh[b - sc - n0] - ol[a - n0] - r['Delta0f'] - r['epsf'] - MARGIN
    return np.maximum(lo, 0.0), hi

def bounds_vec(r, a, b):
    k = r['kind']
    if k == 'phi': return phi_bounds_vec(r, a, b)
    if k == 'mink':
        v = np.array([float(r['cdf'][bb - r['i0']] - r['cdf'][aa - r['i0']]) for aa, bb in zip(a, b)]); return v, v
    if k == 'mix':
        lo, hi = phi_bounds_vec(r['base'], a, b); leb = (b - a) * 2.0 ** -r['D']
        return 0.5 * lo + 0.5 * leb, 0.5 * hi + 0.5 * leb
    raise ValueError(k)

def _flog(fr):  # exact log of a positive Fraction (huge exponents allowed)
    return math.log(fr.numerator) - math.log(fr.denominator) if fr > 0 else -math.inf

def logbounds_vec(r, a, b):
    """(log lo, log hi) of the mass of (a, b]; exact for 'mink' (no float underflow), -inf for a zero bound."""
    if r['kind'] == 'mink':
        v = np.array([_flog(r['cdf'][bb - r['i0']] - r['cdf'][aa - r['i0']]) for aa, bb in zip(a, b)]); return v, v
    lo, hi = bounds_vec(r, a, b)
    with np.errstate(divide='ignore'):
        return np.log(np.maximum(lo, 0.0)), np.log(hi)

def interval_bounds(r, a, b):
    lo, hi = bounds_vec(r, np.array([a]), np.array([b])); return float(lo[0]), float(hi[0])

def mink_run(K, J0, D):
    """Minkowski ?-measure on x in [K 2^-J0, (K+1) 2^-J0], exact at lattice 2^-D."""
    def q(num, den):  # ?(num/den) = 2 sum_k (-1)^(k+1) 2^-(a_1+...+a_k), x = [0; a_1, ..., a_n], exact
        if num == den: return Fraction(1)
        s = Fraction(0); sign = 1; tot = 0
        while num:
            ak, rem = divmod(den, num); den, num = num, rem
            tot += ak; s += sign * Fraction(2, 2 ** tot); sign = -sign
        return s
    i0 = K << (D - J0); top = i0 + (1 << (D - J0)); den = 1 << D
    cdf = [q(i, den) for i in range(i0, top + 1)]   # exact Fractions
    return {'kind': 'mink', 'i0': i0, 'top': top, 'D': D, 'cdf': cdf}

def dev_level(r, lev):
    """enclosures of |r-1/2| for all level-lev dyadic intervals in the window; returns (dlo, dhi, mass_lo)."""
    D = r['D']; size = 1 << (D - lev); n = (r['top'] - r['i0']) // size
    if size < 2 or n < 1: return None
    a = r['i0'] + np.arange(n) * size; m = a + size // 2; b = a + size
    lLl, lLu = logbounds_vec(r, a, m); lRl, lRu = logbounds_vec(r, m, b)
    with np.errstate(over='ignore', invalid='ignore'):
        rlo = 1 / (1 + np.exp(np.clip(lRu - lLl, -700, 700))); rhi = 1 / (1 + np.exp(np.clip(lRl - lLu, -700, 700)))
    rlo = np.where(np.isfinite(lLl), rlo, 0.0); rhi = np.where(np.isfinite(lRl), rhi, 1.0)
    rlo = np.where(np.isnan(rlo), 0.0, rlo); rhi = np.where(np.isnan(rhi), 1.0, rhi)
    dlo = np.where((rlo <= 0.5) & (rhi >= 0.5), 0.0, np.minimum(np.abs(rlo - 0.5), np.abs(rhi - 0.5)))
    dhi = np.maximum(np.abs(rlo - 0.5), np.abs(rhi - 0.5))
    if r['kind'] == 'mink': dmid = dlo
    else:                                                # midpoint ESTIMATE (evidence only, not certified)
        Ll, Lu = bounds_vec(r, a, m); Rl, Ru = bounds_vec(r, m, b)
        Lm, Rm = 0.5 * (Ll + Lu), 0.5 * (Rl + Ru); dmid = np.abs(Lm / np.maximum(Lm + Rm, 1e-300) - 0.5)
    return dlo, dhi, dmid

def deviation_table(runs, levels):
    rows = []
    for lev in levels:
        dl, dh, dm = [], [], []
        for r in runs:
            x = dev_level(r, lev)
            if x is None: continue
            dl.append(x[0]); dh.append(x[1]); dm.append(x[2])
        if not dl: continue
        dl = np.concatenate(dl); dh = np.concatenate(dh); dm = np.concatenate(dm)
        # order statistics are monotone: median(dlo) <= median(true) <= median(dhi)
        rows.append(dict(j=lev, n=int(dl.size), med_lo=float(np.median(dl)), med_hi=float(np.median(dh)),
                         q90_lo=float(np.quantile(dl, .9)), q90_hi=float(np.quantile(dh, .9)),
                         width_med=float(np.median(dh - dl)), med_mid=float(np.median(dm)),
                         mean_sq_lo=float(np.mean(dl ** 2)), mean_sq_hi=float(np.mean(dh ** 2)),
                         heavy={str(t): [float(np.mean(dl > t)), float(np.mean(dh > t))] for t in (0.05, 0.1, 0.2)}))
    return rows

def survival(runs, jstart, jend, cfun, band=None):
    """certified-alive (worst case) and possibly-alive (best case) counts per level. Node alive iff it and both
    lattice neighbours have |log(dens/parent dens)| < c(j), its parent was alive, and (if band) its own density
    stays within exp(+-band) of its level-jstart ancestor's density (the steering target L)."""
    res = {}
    for mode in ('cert', 'poss'):
        tot = np.zeros(jend - jstart + 1, int)
        for r in runs:
            D = r['D']; alive = None; prev = None; root = None
            for lev in range(jstart, jend + 1):
                size = 1 << (D - lev); n = (r['top'] - r['i0']) // size
                a = r['i0'] + np.arange(n) * size; llo, lhi = logbounds_vec(r, a, a + size)
                ldlo, ldhi = llo + lev * math.log(2), lhi + lev * math.log(2)   # log density bounds
                if prev is None:
                    alive = np.ones(n, bool); prev = (ldlo, ldhi); root = (ldlo, ldhi); tot[0] += n; continue
                plo, phi_ = np.repeat(prev[0], 2), np.repeat(prev[1], 2)
                Rlo, Rhi = np.repeat(root[0], 2), np.repeat(root[1], 2)
                with np.errstate(invalid='ignore'):
                    xlo, xhi = ldlo - phi_, ldhi - plo                         # log(dens/parent dens) bounds
                    blo, bhi = ldlo - Rhi, ldhi - Rlo
                tau = cfun(lev)
                if mode == 'cert': g = (xlo > -tau) & (xhi < tau)
                else: g = (xhi > -tau) & (xlo < tau)
                g = np.where(np.isnan(xlo) | np.isnan(xhi), mode == 'poss', g)
                ok = g.copy(); ok[1:] &= g[:-1]; ok[:-1] &= g[1:]; ok[0] = ok[-1] = False
                if band is not None:
                    inb = ((blo > -band) & (bhi < band)) if mode == 'cert' else ((bhi > -band) & (blo < band))
                    ok &= np.where(np.isnan(blo) | np.isnan(bhi), mode == 'poss', inb)
                ok &= np.repeat(alive, 2); alive = ok; prev = (ldlo, ldhi); root = (Rlo, Rhi)
                tot[lev - jstart] += int(ok.sum())
        res[mode] = tot
    return res['cert'], res['poss']

if __name__ == '__main__':
    outdir = sys.argv[1]; args = sys.argv[2:]
    mk = []
    if '--mink' in args:
        i = args.index('--mink'); mk = [int(x) for x in args[i + 1:]]; args = args[:i]
    runs = [load_run(p) for p in args]
    D, J0 = runs[0]['D'], runs[0]['J0']
    mixes = [{'kind': 'mix', 'base': r, 'i0': r['i0'], 'top': r['top'], 'D': D} for r in runs]
    minks = [mink_run(K, J0, D - 2) for K in mk]   # ?-control at lattice 2^-(D-2) (exact)
    levels = list(range(J0, D - 1))
    res = {'phi': deviation_table(runs, levels), 'mix': deviation_table(mixes, levels),
           'mink': deviation_table(minks, list(range(J0, D - 3))) if minks else []}
    taus = {'1/sqrt(j)': lambda j: 1 / math.sqrt(j), '1.5/sqrt(j)': lambda j: 1.5 / math.sqrt(j),
            '2/j': lambda j: 2 / j, '4/j': lambda j: 4 / j}
    js, je = J0 + 4, D - 6
    surv = {}
    for name, f in taus.items():
        surv[name] = {}
        for kind, rr in (('phi', runs), ('mix', mixes), ('mink', minks)):
            if not rr: continue
            jee = min(je, rr[0]['D'] - 6)
            c_, p_ = survival(rr, js, jee, f); surv[name][kind] = {'cert': c_.tolist(), 'poss': p_.tolist(), 'jstart': js}
            c_, p_ = survival(rr, js, jee, f, band=0.5)
            surv[name][kind + '+band0.5'] = {'cert': c_.tolist(), 'poss': p_.tolist(), 'jstart': js}
    json.dump({'deviation': res, 'survival': surv, 'runs': [p for p in args], 'mink_K': mk}, open(f'{outdir}/stats.json', 'w'), indent=1)
    for kind in ('phi', 'mix', 'mink'):
        print(f'## deviation {kind}: j, n, median |r-1/2| in [lo, hi], j*median in [lo, hi], median bracket width, midpoint estimate j*med (not certified), mean (r-1/2)^2 in [lo,hi]')
        for row in res[kind]:
            print(f"{row['j']:3d} {row['n']:8d}  [{row['med_lo']:.4f}, {row['med_hi']:.4f}]  j*med [{row['j']*row['med_lo']:.3f}, {row['j']*row['med_hi']:.3f}]  w={row['width_med']:.1e}  est j*med={row['j']*row['med_mid']:.3f}  E d^2 [{row['mean_sq_lo']:.2e}, {row['mean_sq_hi']:.2e}]  P(d>.1) [{row['heavy']['0.1'][0]:.3f}, {row['heavy']['0.1'][1]:.3f}]  P(d>.2) [{row['heavy']['0.2'][0]:.3f}, {row['heavy']['0.2'][1]:.3f}]")
    for name in surv:
        for kind in surv[name]:
            print(f"## survival tau={name} {kind} from j={js}: cert {surv[name][kind]['cert']}  poss {surv[name][kind]['poss']}")
