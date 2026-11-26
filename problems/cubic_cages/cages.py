"""The four small cubic cages as explicit edge lists, built from their textbook definitions.
  petersen  : Kneser graph K(5,2) (2-subsets of {0..4}, adjacent iff disjoint), 10 vertices
  heawood   : point-line incidence graph of the Fano plane, lines {i, i+1, i+3} mod 7, 14 vertices
  mcgee     : LCF [12,7,-7]^8, 24 vertices
  tutte8    : Tutte-Coxeter graph (Tutte 8-cage), LCF [-13,-9,7,-7,9,13]^5, 30 vertices
Vertices are 0..n-1. Each function returns (n, sorted edge list)."""
from itertools import combinations

def lcf(n, pattern):
    E = set()
    for i in range(n):
        E.add(tuple(sorted((i, (i + 1) % n))))
        E.add(tuple(sorted((i, (i + pattern[i % len(pattern)]) % n))))
    return n, sorted(E)

def petersen():
    S = list(combinations(range(5), 2))
    E = [(i, j) for i, j in combinations(range(10), 2) if not set(S[i]) & set(S[j])]
    return 10, sorted(E)

def heawood():
    E = [(p, 7 + l) for l in range(7) for p in ((l) % 7, (l + 1) % 7, (l + 3) % 7)]
    return 14, sorted(E)

def mcgee():
    return lcf(24, [12, 7, -7])

def tutte8():
    return lcf(30, [-13, -9, 7, -7, 9, 13])

CAGES = {"petersen": (petersen, 5), "heawood": (heawood, 6), "mcgee": (mcgee, 7), "tutte8": (tutte8, 8)}

def girth(n, E):
    """Shortest cycle by BFS from every vertex (independent of the SAT and Lean code)."""
    adj = {v: set() for v in range(n)}
    for u, v in E: adj[u].add(v); adj[v].add(u)
    best = None
    for s in range(n):
        dist, par, q = {s: 0}, {s: -1}, [s]
        for u in q:
            for w in adj[u]:
                if w not in dist:
                    dist[w], par[w] = dist[u] + 1, u; q.append(w)
                elif par[u] != w:
                    L = dist[u] + dist[w] + 1
                    best = L if best is None else min(best, L)
    return best

if __name__ == "__main__":
    for name, (f, g) in CAGES.items():
        n, E = f()
        deg = [sum(v in e for e in E) for v in range(n)]
        print(name, n, len(E), set(deg), girth(n, E), "expected girth", g)
