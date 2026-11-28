"""Assemble R5F.md from R5F.src.md + machine outputs (no typed numbers).
Usage (from problems/erdos50_fc): python3 -I r5f/build_doc.py DIR R5D_CONSTANTS R5E_CONSTANTS
DIR holds R5F.src.md, constants_r5f.out, pair_census.out, pair_plants.out."""
import re, sys
d = sys.argv[1]; s = open(d + '/R5F.src.md').read()
def kv(fn):
    K = {}
    for ln in open(fn):
        if ln.startswith('#') or not ln.strip(): continue
        k, v = ln.split(None, 1); K[k] = v.strip()
    return K
K = kv(d + '/constants_r5f.out'); D = kv(sys.argv[2]); E = kv(sys.argv[3])
cen = open(d + '/pair_census.out').read()
# per level: (cousins per own pair, g=1 cousins own / cousins own, own fraction), keyed by the level printed in the data
lev = {}
for blk in cen.split('## j=')[1:]:
    j = int(blk.split()[0])
    c = re.search(r"cousins omega\(b'\)>=2\s+(\d+)\s+(\d+)\s+[0-9.]+\s+([0-9.]+)", blk)
    g = re.search(r'of which g = 1 \(b = m\)\s+(\d+)\s+(\d+)', blk)
    o = re.search(r'own-dominated \(P\^2 d_J <= 1\) \d+ \(fraction ([0-9.]+)\)', blk)
    lev[j] = (c.group(3), int(g.group(2)) / int(c.group(2)), o.group(1))
assert sorted(lev) == [18, 20, 22, 24]
cous = [lev[j][0] for j in lev]
S = {'cous_lo': min(cous, key=float), 'cous_hi': max(cous, key=float),
     'g1_lo': '%.2f' % min(lev[j][1] for j in lev), 'g1_hi': '%.2f' % max(lev[j][1] for j in lev),
     'own24': lev[24][2],
     'r3': max(re.findall(r"worst phi\(g\)/\(2 beta b'\) ([0-9.]+)", cen), key=float)}
s = re.sub(r'\{\{K:([A-Za-z0-9_]+)\}\}', lambda m: K[m.group(1)], s)
s = re.sub(r'\{\{D:([A-Za-z0-9_]+)\}\}', lambda m: D[m.group(1)], s)
s = re.sub(r'\{\{E:([A-Za-z0-9_]+)\}\}', lambda m: E[m.group(1)], s)
s = re.sub(r'\{\{S:([A-Za-z0-9_]+)\}\}', lambda m: S[m.group(1)], s)
s = s.replace('{{CEN}}', cen.rstrip('\n') + '\n' + open(d + '/pair_plants.out').read().rstrip('\n'))
assert '{{' not in s; sys.stdout.write(s)
