"""Assemble R5D.md from R5D.src.md + machine outputs (no typed numbers). Usage: python3 -I build_doc.py DIR"""
import re, sys
d = sys.argv[1]; s = open(d + '/R5D.src.md').read()
K = {}
for ln in open(d + '/constants_r5d.out'):
    if ln.startswith('#') or not ln.strip(): continue
    k, v = ln.split(None, 1); K[k] = v.strip()
s = re.sub(r'\{\{K:([A-Za-z0-9_]+)\}\}', lambda m: K[m.group(1)], s)
sc = open(d + '/spike_check.out').read().split('\n')
i = next(n for n, ln in enumerate(sc) if ln.startswith('configs '))
spike = '\n'.join(sc[i:]).rstrip('\n') + '\n' + open(d + '/spike_plants.out').read().rstrip('\n')
s = s.replace('{{SPIKE}}', spike)
assert '{{' not in s; sys.stdout.write(s)
