"""Assemble R5G.md from R5G.src.md + machine outputs (no typed numbers).
Usage (from problems/erdos50_fc): python3 -I r5g/build_doc.py DIR R5D_CONSTANTS R5E_CONSTANTS
DIR holds R5G.src.md, constants_r5g.out, level_census.out, level_plants.out."""
import re, sys
d = sys.argv[1]; s = open(d + '/R5G.src.md').read()
def kv(fn):
    K = {}
    for ln in open(fn):
        if ln.startswith('#') or not ln.strip(): continue
        k, v = ln.split(None, 1); K[k] = v.strip()
    return K
K = kv(d + '/constants_r5g.out'); D = kv(sys.argv[2]); E = kv(sys.argv[3])
cen = open(d + '/level_census.out').read()
C = {}
for blk in cen.split('## j=')[1:]:
    j = int(blk.split()[0])                           # key carried in the data, never the block position
    C['r1_%d' % j] = re.search(r'max_\{q<P\} r_q > 1: ([0-9.]+)', blk).group(1)
    C['a2_%d' % j] = re.search(r'argmax at the 2-th largest prime \(r > 1\): ([0-9.]+)', blk).group(1)
assert sorted(int(k[3:]) for k in C if k.startswith('r1_')) == [20, 24, 28, 32]
s = re.sub(r'\{\{K:([A-Za-z0-9_]+)\}\}', lambda m: K[m.group(1)], s)
s = re.sub(r'\{\{D:([A-Za-z0-9_]+)\}\}', lambda m: D[m.group(1)], s)
s = re.sub(r'\{\{E:([A-Za-z0-9_]+)\}\}', lambda m: E[m.group(1)], s)
s = re.sub(r'\{\{C:([A-Za-z0-9_]+)\}\}', lambda m: C[m.group(1)], s)
s = s.replace('{{CEN}}', cen.rstrip('\n') + '\n' + open(d + '/level_plants.out').read().rstrip('\n'))
assert '{{' not in s; sys.stdout.write(s)
