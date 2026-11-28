"""R5b self-test: the enclosure program against an independent brute-force law, plus planted defects.

Truth = law of sum_{p <= Ptrue} B_p a_p, computed by enumerating every subset (numpy, float64 positions;
exact enough at lattice 2^-16, the minimum distance of any atom to a lattice point is printed).
For every dyadic interval (a, b] at levels J0..D inside the window, and every run, checks
lower <= truth <= upper for each (level, index).
Runs:
  finite   : Ptrue = P = 61, FINITE_MODEL=1 (no tail beyond P in the truth)       -> must PASS
  tail     : Ptrue = 89, P = 61, real tail bound                                 -> must PASS
  discard  : as finite with c = 3 (discards active)                              -> must PASS
  plant shift  (hi lattice uses floor shifts everywhere)                          -> must FAIL
  plant dropD  (discarded mass forgotten), c = 3                                 -> must FAIL
  plant notail with Ptrue = 89 (tail ignored)                                    -> must FAIL
  plant sc0 with Ptrue = 89 (tail shift s dropped, eta_T kept)                   -> must FAIL
  vsmall   : finite model, V law range cut at c = 3 (lost V mass nonzero)        -> must PASS
  plant lostV0 / convhalf on vsmall (lost mass ignored / convolution halved)     -> must FAIL
BLIND (not load-bearing in any run here, checked analytically in the review): eta_r (the return probability of
discarded mass is exactly 0 in the discard run) and eta_T (P(T > s) is exactly 0 for the test truth).
Usage: python3 -I selftest.py ENCLOSE_BINARY WORKDIR"""
import sys, os, json, subprocess, math
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from analyse import load_run, interval_bounds

BIN, WD = sys.argv[1], sys.argv[2]
os.makedirs(WD, exist_ok=True)
D, J0, Q, P = 16, 4, 31, 61

def primes(n): return [p for p in range(2, n + 1) if all(p % d for d in range(2, int(p ** .5) + 1))]

def truth_cdf(Ptrue):
    pos = np.zeros(1); w = np.ones(1)
    for p in primes(Ptrue):
        a = -math.log1p(-1.0 / p)
        pos = np.concatenate([pos, pos + a]); w = np.concatenate([w * (1 - 1 / p), w / p])
    x = pos[pos > 0] * 2 ** D
    mind = np.min(np.abs(x - np.round(x)))  # atoms on a lattice point would make (a,b] membership float-fragile
    o = np.argsort(pos); return pos[o], np.cumsum(w[o]), mind

def mass(posw, a, b):  # truth mass of (a*2^-D, b*2^-D]
    pos, cw, _ = posw
    ia = np.searchsorted(pos, a * 2.0 ** -D, side='right'); ib = np.searchsorted(pos, b * 2.0 ** -D, side='right')
    return (cw[ib - 1] if ib > 0 else 0.0) - (cw[ia - 1] if ia > 0 else 0.0)

def run(tag, c, cT, plant, finite, K0, z, cv=None):
    env = dict(os.environ); env.pop('PLANT', None); env.pop('FINITE_MODEL', None)
    if plant: env['PLANT'] = plant
    if finite: env['FINITE_MODEL'] = '1'
    vf = f'{WD}/{tag}_v.bin'
    subprocess.run([BIN, 'vlaw', str(D), str(Q), str(P), str(c if cv is None else cv), vf], check=True, env=env, capture_output=True)
    subprocess.run([BIN, 'win', str(D), str(J0), str(K0), str(z), str(Q), str(c), str(cT), str(P), vf, f'{WD}/{tag}'],
                   check=True, env=env, capture_output=True)
    return load_run(f'{WD}/{tag}')

def check(tag, r, posw):
    i0, top = r['i0'], r['top']; bad = 0; n = 0
    for lev in range(J0, D + 1):
        size = 1 << (D - lev)
        for k in range((top - i0) // size):
            a = i0 + k * size; b = a + size
            lo, hi = interval_bounds(r, a, b)
            n += 1
            t = mass(posw, a, b)
            if not (lo <= t <= hi): bad += 1
    return bad, n

T61 = truth_cdf(61); T89 = truth_cdf(89)
print(f'min atom distance to lattice (cells): P61 {T61[2]:.2e}, P89 {T89[2]:.2e}')
# (tag, c, cT, plant, finite model, truth, expect pass, K0, z)
cases = [('finite', 100, 10, None, True, T61, True, 7, 13), ('tail', 100, 10, None, False, T89, True, 7, 13),
         ('discard', 8, 10, None, True, T61, True, 12, 23),
         ('plant_shift', 100, 10, 'shift', True, T61, False, 7, 13), ('plant_dropD', 8, 10, 'dropD', True, T61, False, 12, 23),
         ('plant_notail', 100, 10, 'notail', False, T89, False, 7, 13),
         ('plant_sc0', 100, 10, 'sc0', False, T89, False, 7, 13)]
# V stage with a short range (vlaw c = 3): lost V mass and the convolution length are load-bearing here
vcases = [('vsmall', 100, 10, None, True, T61, True, 7, 13), ('plant_lostV0', 100, 10, 'lostV0', True, T61, False, 7, 13),
          ('plant_convhalf', 100, 10, 'convhalf', True, T61, False, 7, 13)]
ok_all = True
for tag, c, cT, plant, fin, T, want_pass, K0, z, cv in [x + (None,) for x in cases] + [x + (3,) for x in vcases]:
    r = run(tag, c, cT, plant, fin, K0, z, cv)
    bad, n = check(tag, r, T)
    passed = bad == 0
    verdict = 'OK' if passed == want_pass else 'WRONG'
    if verdict == 'WRONG': ok_all = False
    print(f'{tag:14s} plant={plant or "-":8s} intervals={n} violations={bad} eps={r["epsf"]:.1e} D_lo={float(r["D_lo"]):.3f} '
          f'window mass={float(r["ol"][-1]):.2e} expected={"PASS" if want_pass else "FAIL"} -> {verdict}')
# sieve control: pi(1e9) - pi(1e5) = 50847534 - 9592 = 50837942 (published values); planted: Q = 100003 drops one prime
for tag, q, want in (('sieve', 100000, True), ('plant_sieve', 100003, False)):
    o = subprocess.run([BIN, 'vlaw', '12', str(q), '1000000000', '11', f'{WD}/{tag}.bin'], check=True, capture_output=True, text=True).stdout
    cnt = int(o.split('primes=')[1].split()[0]); passed = cnt == 50837942
    if passed != want: ok_all = False
    print(f'{tag:14s} count={cnt} expected={"PASS" if want else "FAIL"} -> {"OK" if passed == want else "WRONG"}')
print('SELFTEST', 'PASS' if ok_all else 'FAIL')
sys.exit(0 if ok_all else 1)
