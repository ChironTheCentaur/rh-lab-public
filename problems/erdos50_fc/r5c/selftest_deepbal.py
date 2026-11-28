"""Planted self-test for deepbal.py (sets, not sizes). Usage: python3 -I selftest_deepbal.py R5B_DIR

Synthetic exact measure on a window of 2^8 cells (lattice 2^-12): (1-w)*Lebesgue + w*delta at cell `at`.
Truth: a level-j node I (not at the window edge) is (M, tau)-good iff the atom's cell lies outside N_j(I)
(its 3 * 2^(j-?) cells), for w large enough that every interval holding the atom is > tau above the rest.
Checked: the good SET equals the truth for every (j, M) tried and both modes; two planted bugs must change the set:
(1) neighbourhood = node only (no neighbours), (2) descendants taken at depth M-1 instead of M."""
import sys, importlib.util, numpy as np
from fractions import Fraction
here = __file__.rsplit('/', 1)[0] or '.'
spec = importlib.util.spec_from_file_location('deepbal', here + '/deepbal.py'); DB = importlib.util.module_from_spec(spec); spec.loader.exec_module(DB)
A = DB.load_analyse(sys.argv[1])
D, J0 = 12, 4; i0 = 37 << (D - J0); top = i0 + (1 << (D - J0)); w = Fraction(1, 3); tau = 0.5
fails = 0
for at in (i0 + 77, i0 + 128, i0 + 129, i0 + 200):
    cdf = [Fraction(i - i0, top - i0) * (1 - w) + (w if i >= at else 0) for i in range(i0, top + 1)]
    r = {'kind': 'mink', 'i0': i0, 'top': top, 'D': D, 'cdf': cdf}
    for j in (6, 7, 8):
        for M in (0, 1, 2):
            size = 1 << (D - j); n = (top - i0) // size; c = (at - 1 - i0) // size   # node holding cell (at-1, at]
            truth = {i for i in range(1, n - 1) if abs(i - c) > 1}
            for mode in ('cert', 'poss'):
                got = set(np.flatnonzero(DB.good(A, r, j, M, tau, mode)).tolist())
                if got != truth: fails += 1; print('FAIL honest', at, j, M, mode, sorted(got ^ truth))
            # planted bugs
            orig = DB.good
            def bug1(A_, r_, lev, M_, tau_, mode):  # no neighbours
                Ilo, Ihi = DB.level_logdens(A_, r_, lev); flo, fhi = DB.level_logdens(A_, r_, lev + M_); k = 1 << M_
                n_ = Ilo.size; up = fhi[:n_ * k].reshape(n_, k).max(1) - Ilo; dn = Ihi - flo[:n_ * k].reshape(n_, k).min(1)
                g = (up < tau_) & (dn < tau_); g[0] = g[-1] = False; return g
            def bug2(A_, r_, lev, M_, tau_, mode): return orig(A_, r_, lev, max(M_ - 1, 0), tau_, mode)
            for name, b in (('no-neighbours', bug1), ('depth-1', bug2)):
                got = set(np.flatnonzero(b(A, r, j, M, tau, 'cert')).tolist())
                if name == 'depth-1' and M == 0: continue
                caught = got != truth
                print('plant', name, 'caught at' if caught else 'NOT caught at', at, j, M)
                if name == 'no-neighbours' and not caught: fails += 1; print('FAIL plant no-neighbours missed')
# family 2: depth matters. Density 1 outside cells [R0, R1); inside, blocks of 2^(D-LS) cells alternate (1+a), (1-a).
# Levels coarser than LS see density 1 everywhere; a level-(j+M) interval with j+M >= LS inside the region has
# log density log(1-a) < -tau. Truth: good iff j+M < LS, or N_j(I) misses the region.
LS, a = 9, Fraction(3, 5); bs = 1 << (D - LS)
for (R0, R1) in ((i0 + 64, i0 + 96), (i0 + 160, i0 + 224)):
    dens = [1 + (a if ((i - R0) // bs) % 2 == 0 else -a) if R0 <= i < R1 else Fraction(1) for i in range(i0, top)]
    cdf = [Fraction(0)]
    for x in dens: cdf.append(cdf[-1] + x)
    tot = cdf[-1]; cdf = [x / tot for x in cdf]
    r = {'kind': 'mink', 'i0': i0, 'top': top, 'D': D, 'cdf': cdf}
    for j in (6, 7, 8):
        for M in (0, 1, 2, 3):
            size = 1 << (D - j); n = (top - i0) // size
            def hits(i): return max(i0 + (i - 1) * size, R0) < min(i0 + (i + 2) * size, R1)
            truth = {i for i in range(1, n - 1) if j + M < LS or not hits(i)}
            for mode in ('cert', 'poss'):
                got = set(np.flatnonzero(DB.good(A, r, j, M, tau, mode)).tolist())
                if got != truth: fails += 1; print('FAIL honest fam2', R0, j, M, mode, sorted(got ^ truth))
            orig = DB.good
            def bug2(A_, r_, lev, M_, tau_, mode): return orig(A_, r_, lev, max(M_ - 1, 0), tau_, mode)
            if M > 0:
                got = set(np.flatnonzero(bug2(A, r, j, M, tau, 'cert')).tolist())
                caught = got != truth
                print('plant depth-1 fam2', 'caught at' if caught else 'NOT caught at', R0, j, M)
                if caught != (j + M == LS): fails += 1; print('FAIL depth-1 plant pattern', R0, j, M)
# family 3: survival (alive = good and parent alive) on family 1's measure, levels 6..9, against an independent
# recursion over node sets; planted bug: parent array tiled instead of repeated (node k's parent taken as k mod n/2).
def truth_alive(at, js, je, M):
    out, prev = [], None
    for j in range(js, je + 1):
        size = 1 << (D - j); n = (top - i0) // size; c = (at - 1 - i0) // size
        g = {i for i in range(1, n - 1) if abs(i - c) > 1}
        cur = g if prev is None else {i for i in g if i // 2 in prev}
        out.append(cur); prev = cur
    return out
def masks_tiled(A_, r_, js, je, M_, tau_, mode):
    out = []; alive = None
    for lev in range(js, je + 1):
        g = DB.good(A_, r_, lev, M_, tau_(lev), mode)
        alive = g if alive is None else g & np.tile(alive, 2)
        out.append((g, alive))
    return out
tiled_caught = {}
for at in (i0 + 77, i0 + 129, i0 + 200):
    cdf = [Fraction(i - i0, top - i0) * (1 - w) + (w if i >= at else 0) for i in range(i0, top + 1)]
    r = {'kind': 'mink', 'i0': i0, 'top': top, 'D': D, 'cdf': cdf}
    for M in (0, 1, 2):
        tr = truth_alive(at, 6, 9, M)
        for mode in ('cert', 'poss'):
            got = [set(np.flatnonzero(a).tolist()) for _, a in DB.alive_masks(A, r, 6, 9, M, lambda j: tau, mode)]
            if got != tr: fails += 1; print('FAIL honest survival', at, M, mode)
        # per-root counts at the end level (survival()'s roots-alive and best-root outputs) against the truth sets
        for js_ in (6, 7, 8):
            tr_ = truth_alive(at, js_, 9, M); rts = {}
            for k in tr_[-1]: rts[k >> (9 - js_)] = rts.get(k >> (9 - js_), 0) + 1
            want = (len(rts), max(rts.values(), default=0))
            _, _, ra, bst = DB.survival(A, [r], js_, 9, M, lambda j: tau, 'cert')
            if (ra, bst) != want: fails += 1; print('FAIL per-root counts', at, M, js_, (ra, bst), want)
        bad = [set(np.flatnonzero(a).tolist()) for _, a in masks_tiled(A, r, 6, 9, M, lambda j: tau, 'cert')]
        caught = bad != tr
        print('plant tiled-parent', 'caught at' if caught else 'NOT caught at', at, M)
        tiled_caught.setdefault(M, []).append(caught)
for M, cs in tiled_caught.items():   # a symmetric dead region hides the bug; each M needs one catch
    if not any(cs): fails += 1; print('FAIL plant tiled-parent missed at every atom, M =', M)
print('SELFTEST', 'PASS' if fails == 0 else f'FAIL ({fails})')
