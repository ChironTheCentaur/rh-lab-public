#!/usr/bin/env python3
"""Independent re-derivation: sorear's riemann.tm (NQL named-state output) -> the (Q,2) table cells,
compared with the table cryptids' Machines.lean loads. Written from the .tm format alone."""
import sys, re
tm, table = sys.argv[1], sys.argv[2]
rows = []
for line in open(tm, encoding="utf-8"):
    line = line.strip()
    if not line: continue
    name, rhs = [s.strip() for s in line.split("=", 1)]
    t = rhs.split()
    assert len(t) == 6, line
    rows.append((name, [(t[0], t[1], t[2]), (t[3], t[4], t[5])]))
names = [n for n, _ in rows]
assert len(set(names)) == len(names)
order = ["!ENTRY"] + [n for n in names if n != "!ENTRY"]
idx = {n: i for i, n in enumerate(order)}
undefined = set()
cells = {}
for n, trs in rows:
    out = []
    for w, d, nxt in trs:
        assert w in "01" and d in "LR", (n, w, d)
        if nxt not in idx: undefined.add(nxt); out.append("---")
        else: out.append(f"{w}{d}{idx[nxt]}")
    cells[idx[n]] = out
mine = [cells[i] for i in range(len(order))]
theirs = []
for raw in open(table, encoding="utf-8"):
    l = raw.split("#")[0].strip()
    if l: theirs.append(l.split())
print("states", len(order), "undefined targets (halt):", sorted(undefined))
print("table rows", len(theirs))
diff = [i for i in range(max(len(mine), len(theirs))) if i >= len(mine) or i >= len(theirs) or mine[i] != theirs[i]]
print("rows differing:", len(diff), diff[:10])
sys.exit(1 if diff or len(mine) != len(theirs) else 0)
