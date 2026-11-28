"""Median and mean log(density / window mean density) per level, enclosures (EVIDENCE). Usage: python3 -I meddens.py R5B_DIR PROD/w*"""
import sys, math, importlib.util, numpy as np
spec = importlib.util.spec_from_file_location('analyse', sys.argv[1] + '/analyse.py'); A = importlib.util.module_from_spec(spec); spec.loader.exec_module(A)
runs = [A.load_run(p) for p in sys.argv[2:]]
for lev in range(14, 25):
    rel_lo, rel_hi = [], []
    for r in runs:
        D = r['D']; size = 1 << (D - lev); n = (r['top'] - r['i0']) // size; a = r['i0'] + np.arange(n) * size
        lo, hi = A.bounds_vec(r, a, a + size); tot = A.bounds_vec(r, np.array([r['i0']]), np.array([r['i0'] + n * size]))
        # density relative to the window's mean density (log)
        with np.errstate(divide='ignore'):
            rel_lo.append(np.log(np.maximum(lo, 1e-300)) - math.log(tot[1][0] / n)); rel_hi.append(np.log(hi) - math.log(tot[0][0] / n))
    lo = np.concatenate(rel_lo); hi = np.concatenate(rel_hi)
    print(lev, lo.size, 'median log(dens/window mean) in [%.3f, %.3f]' % (np.median(lo), np.median(hi)), ' mean in [%.3f, %.3f]' % (lo[np.isfinite(lo)].mean() if np.all(np.isfinite(lo)) else -np.inf, hi.mean()))
