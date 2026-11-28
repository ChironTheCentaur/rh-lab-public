"""Constants and the Poisson-model hazard scale for R5C2.md §2-§3 (prints every number the prose quotes).
Usage: python3 -I model_count.py subtree.json"""
import sys, json, math
from mpmath import mp, zeta, euler, exp, log
mp.dps = 30
print('e^-gamma            =', mp.nstr(exp(-euler), 12))
print('1 - e^-gamma        =', mp.nstr(1 - exp(-euler), 12))
print('zeta2 zeta3/zeta6   =', mp.nstr(zeta(2) * zeta(3) / zeta(6), 12), "(classical: #{m: phi(m) <= x} ~ this * x)")
print('3 * that * e^-gamma =', mp.nstr(3 * zeta(2) * zeta(3) / zeta(6) * exp(-euler), 12))
r = json.load(open(sys.argv[1]))
print('\nModel hazard scale H = 3*2^M/(tau*j) (unknown O(1) factor 1/L\') vs certified pooled hazard of the BAND-CERTIFIED')
print('certified-alive parents (n of N: N = all certified-alive parents at levels js..je-1), rows sorted by H:')
print('| M | tau | H at j=20 | j where H = 1/2 | phi pooled hazard, certified enclosure | mix pooled hazard |')
print('|---|---|---|---|---|---|')
rows = []   # printed sorted by H
enc = {}
for k in r['banded']:
    M, t, law = k.split(' ')
    if law != 'phi': continue
    Mv = int(M[2:]); tv = 1.5 / math.sqrt(20) if 'sqrt' in t else float(t[4:])
    def pooled(key, keep=None):
        n = c = p = 0
        for (nn, cc, pp) in r['banded'][key]['hazard'].values(): n += nn; c += cc; p += pp
        N = sum(r['roots'][key]['tot_cert'][:-1])
        if keep is not None and n: keep[key] = (1 - p / (2 * n), 1 - c / (2 * n))
        return '[%.2f, %.2f] (n=%d of %d)' % (1 - p / (2 * n), 1 - c / (2 * n), n, N) if n else 'no parents (N=%d)' % N
    H = 3 * 2 ** Mv / (tv * 20)
    jhalf = (2 ** (Mv + 2)) ** 2 if 'sqrt' in t else 6 * 2 ** Mv / tv   # 3*2^M*sqrt(j)/(1.5 j) = 1/2  <=>  j = 4^(M+2)
    rows.append((H, f'| {Mv} | {t[4:]} | {H:.2f} | {jhalf:.0f} | {pooled(k, enc)} | {pooled(k.replace("phi", "mix"), enc)} |', k))
for H, line, k in sorted(rows): print(line)
print('\nCertified inversions of the H order (H_a < H_b but hazard_a certified > hazard_b: lo_a > hi_b):')
for law in ('phi', 'mix'):
    for Ha, _, ka in rows:
        for Hb, _, kb in rows:
            a, b = ka.replace('phi', law), kb.replace('phi', law)
            if Ha < Hb and a in enc and b in enc and enc[a][0] > enc[b][1]:
                print(f'  {law}: {ka[:-4]} (H={Ha:.2f}) [{enc[a][0]:.3f}, {enc[a][1]:.3f}]  >  {kb[:-4]} (H={Hb:.2f}) [{enc[b][0]:.3f}, {enc[b][1]:.3f}]')
