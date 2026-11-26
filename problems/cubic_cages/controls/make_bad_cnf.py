"""Planted defect for plant_bfs.py: copies a McGee-size (n=24) certificate CNF and appends ONE unsound clause,
the negation of a 7-cycle of a BFS labelling of the McGee graph. plant_bfs.py must then report PLANT FAIL.
Usage: python3 make_bad_cnf.py good24.cnf bad24.cnf"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
import cages, networkx as nx
n, E = cages.mcgee(); pairs = [(u, v) for u in range(n) for v in range(u + 1, n)]; var = {p: i + 1 for i, p in enumerate(pairs)}
L = [l for l in open(sys.argv[1]) if l[0] not in "cp"]
adj = {v: [] for v in range(n)}
for u, v in E: adj[u].append(v); adj[v].append(u)
lab, q = {0: 0}, [0]
for u in q:
    for w in sorted(adj[u]):
        if w not in lab: lab[w] = len(lab); q.append(w)
G = nx.Graph([(lab[u], lab[v]) for u, v in E]); c = next(c for c in nx.simple_cycles(G, length_bound=7) if len(c) == 7)
L.append(" ".join(str(-var[tuple(sorted((c[i], c[(i + 1) % 7])))]) for i in range(7)) + " 0\n")
open(sys.argv[2], "w").write(f"p cnf {len(pairs)} {len(L)}\n" + "".join(L)); print("planted 7-cycle clause", c)
