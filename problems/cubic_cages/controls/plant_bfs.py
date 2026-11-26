"""Positive control for the encoding (shares no code with cagesat.py except reading the CNF): for a cage,
every BFS labelling from every root, with 4 random sibling orders each, must satisfy every non-BLK clause of the
certificate CNF at that n (the soundness argument says some BFS labelling of any such graph satisfies them all),
and, for a uniqueness run, its edge set must be one of the blocked models (else CNF + blocks could not be UNSAT).
Usage: python3 plant_bfs.py NAME|cegar.json cert.cnf [models.txt]   (cegar.json: a SAT run's model, for the n > 32 path)"""
import sys, random, os
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
import cages
name, cnf = sys.argv[1], sys.argv[2]
models = sys.argv[3] if len(sys.argv) > 3 else None
if name.endswith(".json"):   # a search's own SAT model as the plant: {"n","g","model"} (cegar.json)
    _d = __import__("json").load(open(name)); n, g, CE = _d["n"], _d["g"], [tuple(e) for e in _d["model"]]
    assert cages.girth(n, CE) >= g and all(sum(v in e for e in CE) == 3 for v in range(n)), "plant is not cubic of girth >= g"
else:
    f, g = cages.CAGES[name]; n, CE = f()
pairs = [(u, v) for u in range(n) for v in range(u + 1, n)]
var = {p: i + 1 for i, p in enumerate(pairs)}
adj = {v: [] for v in range(n)}
for u, v in CE: adj[u].append(v); adj[v].append(u)
blk = set()
if models:
    for line in open(models):
        blk.add(frozenset(tuple(sorted(map(int, t.split("-")))) for t in line.split()))
clauses = [[int(x) for x in l.split()[:-1]] for l in open(cnf) if l[0] not in "cp" and l.strip()]
rng = random.Random(1)
tried = viol = notblk = 0
for root in range(n):
    for _ in range(4):
        lab, q = {root: 0}, [root]
        for u in q:
            ch = [w for w in adj[u] if w not in lab]; rng.shuffle(ch)
            for w in ch: lab[w] = len(lab); q.append(w)
        E = frozenset(tuple(sorted((lab[u], lab[v]))) for u, v in CE)
        T = {var[p] for p in E}
        tried += 1
        if models and E not in blk: notblk += 1
        bad = [c for c in clauses if not any((l > 0) == (abs(l) in T) for l in c)]
        own = frozenset(-var[p] for p in E)   # the BLK clause of this very labelling, if it is a blocked model
        if [c for c in bad if frozenset(c) != own]:
            viol += 1
print(f"{name}: {tried} BFS labellings; violating a non-BLK clause: {viol}; not among blocked models: {notblk}")
print("PLANT PASS" if viol == 0 and notblk == 0 else "PLANT FAIL")
