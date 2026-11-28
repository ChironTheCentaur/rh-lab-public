"""Tables for R5C2.md from subtree.json (no typed numbers). Usage: python3 -I gen_tables2.py subtree.json"""
import sys, json
r = json.load(open(sys.argv[1]))
print('Table A. Per-root (start level 18) growth verdicts. cert = roots CERTIFIED to grow by g at every level;')
print('nr = roots NOT REFUTED (the certified data allow it). Best root: certified / possible alive counts per level.\n')
print('| M | tau | law | levels | total alive cert (j=18..end) | g=1: cert / nr | g=1.5: cert / nr | best root cert | best root poss |')
print('|---|---|---|---|---|---|---|---|---|')
for k, v in r['roots'].items():
    M, t, law = k.split(' '); b = v['best_root']
    print(f"| {M[2:]} | {t[4:]} | {law} | {v['js']}..{v['je']} | {' → '.join(map(str, v['tot_cert']))} | "
          f"{len(v['g=1.0 certified'])} / {v['g=1.0 not_refuted']} | {len(v['g=1.5 certified'])} / {v['g=1.5 not_refuted']} | "
          f"{b['cert']} | {b['poss']} |")
print('\nTable B. Hazard of certified-alive parents by certified log2-density band b (u-units), pooled over levels')
print('j = 18..end-1 and the 24 windows: n parents, hazard enclosure [1 - poss_good/2n, 1 - cert_good/2n].\n')
keys = list(r['banded'])
bands = sorted({int(x.split(',')[1]) for k in keys for x in r['banded'][k]['hazard']})
print('| M tau law | ' + ' | '.join(f'b={b}' for b in bands) + ' |'); print('|---' * (len(bands) + 1) + '|')
for k in keys:
    agg = {}
    for jb, (n, c, p) in r['banded'][k]['hazard'].items():
        b = int(jb.split(',')[1]); a = agg.setdefault(b, [0, 0, 0]); a[0] += n; a[1] += c; a[2] += p
    cells = [(f'{agg[b][0]}: [{1 - agg[b][2] / (2 * agg[b][0]):.2f}, {1 - agg[b][1] / (2 * agg[b][0]):.2f}]' if b in agg else '') for b in bands]
    print(f'| {k} | ' + ' | '.join(cells) + ' |')
print('\nTable C. rho_j(b): interior level-j nodes certified in band b / possibly in band b / all, phi, level 18 and 22.\n')
k = 'M=0 tau=1.0 phi'; rho = r['banded'][k]['rho']
print('| j | ' + ' | '.join(f'b={b}' for b in range(-9, 6)) + ' |'); print('|---' * 16 + '|')
for j in (18, 22):
    print(f'| {j} | ' + ' | '.join('%d/%d/%d' % tuple(rho[f'{j},{b}']) for b in range(-9, 6)) + ' |')
