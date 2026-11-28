"""Assemble R5H.md from R5H.src.md + machine outputs (no typed numbers).
Usage (from problems/erdos50_fc): python3 -I r5h/build_doc.py DIR
DIR holds R5H.src.md, constants_r5h.out, split_check.out, split_plants.out."""
import re, sys
d = sys.argv[1]; s = open(d + '/R5H.src.md').read()
K = {}
for ln in open(d + '/constants_r5h.out'):
    if ln.startswith('#') or not ln.strip(): continue
    k, v = ln.split(None, 1); K[k] = v.strip()
split = open(d + '/split_check.out').read().rstrip('\n')
plants = open(d + '/split_plants.out').read().rstrip('\n')
assert split.endswith('SPLITCHECK PASS')
assert sorted(plants.split('\n')) == ['PLANT P1 caught', 'PLANT P2 caught', 'PLANT P3 caught']   # sets, keyed by name
s = re.sub(r'\{\{K:([A-Za-z0-9_]+)\}\}', lambda m: K[m.group(1)], s)
s = s.replace('{{SPLIT}}', split + '\n' + plants)
assert '{{' not in s; sys.stdout.write(s)
