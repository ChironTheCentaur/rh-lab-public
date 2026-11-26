"""Checks a models file from a uniqueness run (shares no code with cagesat.py): every line is a labelled
graph on 0..n-1 that is cubic, has girth >= g (cycle search from the definition: BFS from every vertex),
and is isomorphic to the named cage of cages.py, by an explicit bijection that is then checked edge by edge.
Prints the count and 'MODELS OK'. Usage: python3 check_models.py NAME models.txt"""
import sys
import networkx as nx
import cages
name, path = sys.argv[1], sys.argv[2]
f, g = cages.CAGES[name]
n, CE = f()
C = nx.Graph(CE)
cset = {frozenset(e) for e in CE}
k = 0; seen = set()
for line in open(path):
    es = [tuple(map(int, t.split("-"))) for t in line.split()]
    key = frozenset(frozenset(x) for x in es)
    assert key not in seen, "duplicate model"; seen.add(key)
    H = nx.Graph(es)
    assert sorted(H.nodes) == list(range(n)) and all(d == 3 for _, d in H.degree), "not cubic on 0..n-1"
    assert cages.girth(n, es) >= g, "girth"
    gm = nx.algorithms.isomorphism.GraphMatcher(H, C)
    phi = next(gm.isomorphisms_iter(), None)
    assert phi is not None, "not isomorphic"
    assert len(set(phi.values())) == n and {frozenset((phi[u], phi[v])) for u, v in es} == cset, "bad map"
    k += 1
print(f"{name}: {k} models, all cubic, girth >= {g}, isomorphic to the cage by a checked bijection")
print("MODELS OK")
