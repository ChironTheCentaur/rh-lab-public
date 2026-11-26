"""Independent soundness check of a certificate CNF (shares no code with cagesat.py).
Claim certified by UNSAT of the CNF: no connected cubic graph on n vertices has girth >= g
(with --models M: every connected cubic graph on n vertices of girth >= g has, under some BFS labelling,
exactly the edge set of one of the labelled graphs in M; check_models.py checks each is the cage).
That follows if EVERY clause is satisfied by SOME BFS labelling of EVERY such graph. Clause types
(literal = edge {u,v}, variable k <-> k-th pair (u<v) in lexicographic order):
  CYC  all literals negative; the edges form ONE simple cycle of length 3..g-1
       (true in every graph of girth >= g, under every labelling)
  AM3  4 negative literals, all edges at one vertex v      (degree <= 3)
  AL3  n-3 positive literals, all edges at one vertex v     (degree >= 3: misses only 2 partners)
  BFS  one of the BFS-labelling clauses (a) e(0,j) j=1..3, (b) OR_{w<v} e(v,w),
       (c) -e(v+1,u) | OR_{w<u} e(v+1,w) | OR_{w<=u, w<v} e(v,w); every connected cubic graph has a
       labelling (BFS dequeue order) satisfying all of them simultaneously (argued in
       problems/erdos64_f4_n30/f4sat.py; the clause set is regenerated here)
  BLK  (only with --models) all negative, equal to the full edge set of one graph listed in M
       (true for every labelled graph except that one)
Exit 0 iff all pass. Usage: python3 validate_cnf.py n g file.cnf [--models M]"""
import sys
n, g, path = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
models = sys.argv[5] if len(sys.argv) > 5 and sys.argv[4] == "--models" else None
pairs = [(u, v) for u in range(n) for v in range(u + 1, n)]
var = {p: i + 1 for i, p in enumerate(pairs)}
def e(u, v): return var[(min(u, v), max(u, v))]
bfs = set()
for j in (1, 2, 3): bfs.add((e(0, j),))
for v in range(1, n): bfs.add(tuple(sorted(e(v, w) for w in range(v))))
for v in range(1, n - 1):
    for u in range(v + 1):
        c = [-e(v + 1, u)] + [e(v + 1, w) for w in range(u)] + [e(v, w) for w in range(v) if w <= u]
        bfs.add(tuple(sorted(c)))
blk = set()
if models:
    for line in open(models):
        es = [tuple(sorted(map(int, t.split("-")))) for t in line.split()]
        blk.add(tuple(sorted(-e(u, v) for u, v in es)))
def single_cycle(edges):
    if len(set(edges)) != len(edges): return None
    adj = {}
    for u, v in edges:
        adj.setdefault(u, []).append(v); adj.setdefault(v, []).append(u)
    if any(len(a) != 2 for a in adj.values()): return None
    start = next(iter(adj)); prev, cur, seen = None, start, 1
    while True:
        nxt = adj[cur][0] if adj[cur][0] != prev else adj[cur][1]
        if nxt == start: break
        prev, cur, seen = cur, nxt, seen + 1
    return seen if seen == len(adj) == len(edges) else None
counts = {"CYC": {}, "AM3": 0, "AL3": 0, "BFS": 0, "BLK": 0}
bad = 0; header = None; m = 0
for line in open(path):
    if line.startswith("p"):
        header = line.split(); continue
    if line.startswith("c") or not line.strip(): continue
    lits = [int(t) for t in line.split()]
    assert lits[-1] == 0 and 0 not in lits[:-1], line
    lits = lits[:-1]; m += 1
    if any(abs(l) > len(pairs) for l in lits): bad += 1; continue
    edges = [pairs[abs(l) - 1] for l in lits]
    key = tuple(sorted(lits))
    if key in bfs: counts["BFS"] += 1; continue
    if key in blk: counts["BLK"] += 1; continue
    if all(l < 0 for l in lits):
        L = single_cycle(edges)
        if L is not None and 3 <= L < g: counts["CYC"][L] = counts["CYC"].get(L, 0) + 1; continue
        if len(lits) == 4 and len(set(lits)) == 4:
            common = set(edges[0]).intersection(*map(set, edges[1:]))
            if len(common) == 1: counts["AM3"] += 1; continue
    if all(l > 0 for l in lits) and len(set(lits)) == n - 3:
        common = set(edges[0]).intersection(*map(set, edges[1:]))
        if len(common) == 1: counts["AL3"] += 1; continue
    bad += 1
    if bad <= 5: print("UNSOUND clause:", lits, edges)
ok = header == ["p", "cnf", str(len(pairs)), str(m)] and bad == 0
counts["CYC"] = dict(sorted(counts["CYC"].items()))
print(f"n={n} g={g} header={header} clauses={m} {counts} unsound={bad}")
print("VALID" if ok else "INVALID")
sys.exit(0 if ok else 1)
