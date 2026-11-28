"""Assemble R5E.md from R5E.src.md + machine outputs (no typed numbers). Usage: python3 -I build_doc.py DIR"""
import re, sys
d = sys.argv[1]; s = open(d + '/R5E.src.md').read()
K = {}
for ln in open(d + '/constants_r5e.out'):
    if ln.startswith('#') or not ln.strip(): continue
    k, v = ln.split(None, 1); K[k] = v.strip()
s = re.sub(r'\{\{K:([A-Za-z0-9_]+)\}\}', lambda m: K[m.group(1)], s)
sc = open(d + '/sibling_check.out').read()
S = {'inJ': re.search(r'fraction of cells with a top sibling in J: ([0-9.]+)', sc).group(1),
     'worst': re.search(r'worst lhs/bound ([0-9.]+)', sc).group(1)}
s = re.sub(r'\{\{S:([A-Za-z]+)\}\}', lambda m: S[m.group(1)], s)
s = s.replace('{{SIB}}', sc.rstrip('\n') + '\n' + open(d + '/sibling_plants.out').read().rstrip('\n'))
assert '{{' not in s; sys.stdout.write(s)
