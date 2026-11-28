"""R5c2: per-subtree hazard (C2's own form), depth M = 4, and hazard by density band (EVIDENCE, not a result).

Builds on r5c/deepbal.py (imported, not copied): good(), alive_masks(), level_logdens().

1. Per-root certified growth. C2 (R5C_LEMMAS.md §3) asks for ONE level-j0 node whose alive subtree satisfies
   alive_{j+1} >= 2(1 - theta) alive_j at every level, theta < 1/2. For a root (start-level node) let c_j, p_j be its
   certified (lower-bound) and possible (upper-bound) alive counts at level j. The true per-level ratio lies in
   [c_{j+1}/p_j, p_{j+1}/c_j]. A root is
     CERTIFIED for growth factor g   iff  c_{j+1} >= g * p_j  at every level  (and p_js > 0),
     NOT REFUTED for g               iff  p_{j+1} >= g * c_j  at every level  (and p_end > 0).
   g = 1 is theta = 1/2 (non-shrinking), g = 1.5 is theta = 1/4.
2. Banded hazard. For a level j, the parents are the certified-alive nodes whose log2 density (u-units) is certified
   to lie in [b, b+1) (floor(log2 lo) == floor(log2 hi) == b). Their children are alive iff good (the parent is
   alive), so the hazard of THAT parent set lies in [1 - poss_good/(2n), 1 - cert_good/(2n)].
   Also rho_j(b) = fraction of interior level-j nodes certified in band b (cert) or possibly in it (poss).

Usage: python3 -I subtree.py R5B_DIR OUT.json RUNPREFIX... [--mink K...]"""
import sys, json, math, importlib.util
import numpy as np

HERE = __file__.rsplit('/', 1)[0] or '.'
_spec = importlib.util.spec_from_file_location('deepbal', HERE + '/../r5c/deepbal.py')
DB = importlib.util.module_from_spec(_spec); _spec.loader.exec_module(DB)
LN2 = math.log(2)
GROWTH = (1.0, 1.5)
BANDS = range(-12, 13)   # log2 density bands reported for rho (u-units)

def per_root_counts(A, r, js, je, M, tau, mode):
    """list over levels js..je of per-root alive counts (array of length #roots)."""
    ms = DB.alive_masks(A, r, js, je, M, tau, mode); nroot = ms[0][1].size
    return [np.bincount(np.flatnonzero(al) >> (i), minlength=nroot) for i, (g, al) in enumerate(ms)]

def root_table(A, runs, js, je, M, tau):
    """per (run index, root index): certified and possible per-level alive counts; and the growth verdicts."""
    rows = {}
    for ri, r in enumerate(runs):
        c = per_root_counts(A, r, js, je, M, tau, 'cert'); p = per_root_counts(A, r, js, je, M, tau, 'poss')
        for k in range(c[0].size):
            rows[(ri, k)] = ([int(x[k]) for x in c], [int(x[k]) for x in p])
    return rows

def root_verdicts(rows):
    out = {}
    for g in GROWTH:
        cert = sorted(key for key, (c, p) in rows.items()
                      if p[0] > 0 and all(c[i + 1] >= g * p[i] for i in range(len(c) - 1)))
        notref = sorted(key for key, (c, p) in rows.items()
                        if p[-1] > 0 and all(p[i + 1] >= g * c[i] for i in range(len(c) - 1)))
        out[g] = (cert, notref)
    return out

def band_of(lo, hi):
    """certified log2 band: floor(lo/ln2) if equal to floor(hi/ln2), else None (lo, hi are natural logs)."""
    with np.errstate(invalid='ignore'):
        bl = np.floor(lo / LN2); bh = np.floor(hi / LN2)
    ok = np.isfinite(bl) & np.isfinite(bh) & (bl == bh)
    return np.where(ok, bl, np.nan)

def banded(A, runs, js, je, M, tau):
    """{(j, b): [n_parents, cert_good_children, poss_good_children]} and {(j, b): [cert_nodes, poss_nodes, all_nodes]}."""
    haz, rho = {}, {}
    for r in runs:
        mc = DB.alive_masks(A, r, js, je, M, tau, 'cert'); mp = DB.alive_masks(A, r, js, je, M, tau, 'poss')
        for i, lev in enumerate(range(js, je + 1)):
            lo, hi = DB.level_logdens(A, r, lev); b = band_of(lo, hi); n = lo.size
            interior = np.zeros(n, bool); interior[1:-1] = True
            # rho: certified in band bb (b == bb); possibly in band bb ([lo, hi] meets [bb, bb+1)); all interior nodes
            with np.errstate(invalid='ignore'):
                blo = np.floor(lo / LN2); bhi = np.floor(hi / LN2)
            for bb in BANDS:
                e = rho.setdefault((lev, bb), [0, 0, 0])
                e[0] += int((interior & (b == bb)).sum())
                e[1] += int((interior & (blo <= bb) & (bhi >= bb)).sum()); e[2] += int(interior.sum())
            if lev == je: continue
            par = mc[i][1] & np.isfinite(b)
            gc, gp = mc[i + 1][0], mp[i + 1][0]
            for bb in np.unique(b[par]):
                sel = np.flatnonzero(par & (b == bb)); ch = np.concatenate([2 * sel, 2 * sel + 1])
                e = haz.setdefault((lev, int(bb)), [0, 0, 0])
                e[0] += sel.size; e[1] += int(gc[ch].sum()); e[2] += int(gp[ch].sum())
    return haz, rho

def main():
    r5b, out = sys.argv[1], sys.argv[2]; args = sys.argv[3:]; mk = []
    if '--mink' in args:
        i = args.index('--mink'); mk = [int(x) for x in args[i + 1:]]; args = args[:i]
    A = DB.load_analyse(r5b)
    runs = [A.load_run(p) for p in args]; D, J0 = runs[0]['D'], runs[0]['J0']
    kinds = {'phi': runs,
             'mix': [{'kind': 'mix', 'base': r, 'i0': r['i0'], 'top': r['top'], 'D': D} for r in runs],
             'mink': [A.mink_run(K, J0, D - 2) for K in mk]}
    taus = {'0.5': lambda j: 0.5, '1.0': lambda j: 1.0, '1.5/sqrt(j)': lambda j: 1.5 / math.sqrt(j)}
    res = {'roots': {}, 'banded': {}}
    js = J0 + 4
    for M in (0, 1, 2, 3, 4):
        for tn, tf in taus.items():
            for kind, rr in kinds.items():
                if not rr: continue
                je = min(rr[0]['D'] - 6, 26) - M
                if je <= js: continue
                rows = root_table(A, rr, js, je, M, tf); v = root_verdicts(rows)
                best = max(rows.items(), key=lambda kv: (min((kv[1][0][i + 1] / kv[1][1][i]) if kv[1][1][i] else 0.0
                                                            for i in range(len(kv[1][0]) - 1)), kv[1][0][-1]))
                key = f'M={M} tau={tn} {kind}'
                res['roots'][key] = {
                    'js': js, 'je': je,
                    'tot_cert': [int(sum(c[i] for c, p in rows.values())) for i in range(je - js + 1)],
                    'tot_poss': [int(sum(p[i] for c, p in rows.values())) for i in range(je - js + 1)],
                    **{f'g={g} certified': [list(k) for k in v[g][0]] for g in GROWTH},
                    **{f'g={g} not_refuted': len(v[g][1]) for g in GROWTH},
                    'best_root': {'run': best[0][0], 'root': best[0][1], 'cert': best[1][0], 'poss': best[1][1]}}
                print(key, f'j={js}..{je}', {f'g={g}': (len(v[g][0]), len(v[g][1])) for g in GROWTH},
                      'best', best[1], flush=True)
                if kind in ('phi', 'mix') and M in (0, 2, 4):
                    haz, rho = banded(A, rr, js, je, M, tf)
                    res['banded'][key] = {'hazard': {f'{j},{b}': v_ for (j, b), v_ in sorted(haz.items())},
                                          'rho': {f'{j},{b}': v_ for (j, b), v_ in sorted(rho.items())}}
    res['runs'] = sorted(p.rsplit('/', 1)[-1] for p in args); res['mink_K'] = mk
    json.dump(res, open(out, 'w'), indent=1, sort_keys=True)

if __name__ == '__main__':
    main()
