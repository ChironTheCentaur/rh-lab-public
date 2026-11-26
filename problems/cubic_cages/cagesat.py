"""SAT search for cubic graphs of girth >= g on n vertices, by CEGAR over short cycles.
Encoding (edge variables only; var(u,v) = 1 + index of (u,v), u<v, lexicographic), the same as
problems/erdos64_f4_n30/mkcnf.py except for the cycle lengths:
  degree exactly 3 (AM3: every 4 edges at v not all present; AL3: every n-3 partners of v not all absent),
  every triangle and 4-cycle forbidden statically (for n > LAZY_N the AM3 clauses and 4-cycles are instead
  added lazily, when a model violates them, and recorded in the checkpoint as "deg v a b c d" / cycle lines), BFS-labelling symmetry breaking (as f4),
  plus every cycle of length 5..g-1 met in a model (the checkpoint), each as one clause.
Modes:
  cegar N G OUTDIR            -> OUTDIR/ckpt.txt (blocked cycles), OUTDIR/cegar.json (verdict UNSAT or a SAT model)
  enum  N G OUTDIR            -> as cegar, but each model of girth >= G is written to OUTDIR/models.txt and
                                 blocked (clause = its edge set negated); ends when UNSAT (uniqueness runs)
  mkcnf N G OUTDIR OUT.cnf    -> static CNF + ckpt cycles (+ models.txt blocks if present), for the proof run"""
import sys, json, time
from itertools import combinations
from pysat.solvers import Cadical195

LAZY_N = 32   # above this, degree <= 3 and 4-cycles are added lazily (AM3 alone is n*C(n-1,4) clauses)

def static(n):
    idx = {}
    for u in range(n):
        for v in range(u + 1, n):
            idx[(u, v)] = len(idx) + 1
    E = lambda u, v: idx[(min(u, v), max(u, v))]
    cls = []
    for v in range(n):
        others = [u for u in range(n) if u != v]
        if n <= LAZY_N:
            for S in combinations(others, 4):
                cls.append([-E(v, u) for u in S])
        for S in combinations(others, n - 3):
            cls.append([E(v, u) for u in S])
    for a, b, c in combinations(range(n), 3):
        cls.append([-E(a, b), -E(b, c), -E(c, a)])
    for a, b, c, d in (combinations(range(n), 4) if n <= LAZY_N else ()):
        for (p, q, r, s) in ((a, b, c, d), (a, c, b, d), (a, b, d, c)):
            cls.append([-E(p, q), -E(q, r), -E(r, s), -E(s, p)])
    cls += [[E(0, 1)], [E(0, 2)], [E(0, 3)]]
    for v in range(1, n):
        cls.append([E(v, w) for w in range(v)])
    for v in range(1, n - 1):
        x = v + 1
        for u in range(x):
            cls.append([-E(x, u)] + [E(x, w) for w in range(u)] + [E(v, w) for w in range(min(u + 1, v))])
    return idx, E, cls

def short_cycles(n, edges, g):
    """All shortest cycles through each vertex with length < g (BFS, one per closing edge)."""
    adj = {v: [] for v in range(n)}
    for u, v in edges: adj[u].append(v); adj[v].append(u)
    found = set()
    for s in range(n):
        dist, par, q = {s: 0}, {s: None}, [s]
        for u in q:
            if 2 * dist[u] + 1 >= g: break
            for w in adj[u]:
                if w not in dist:
                    dist[w], par[w] = dist[u] + 1, u; q.append(w)
                elif w != par[u] and dist[u] + dist[w] + 1 < g:
                    pu, pw = [u], [w]
                    while par[pu[-1]] is not None: pu.append(par[pu[-1]])
                    while par[pw[-1]] is not None: pw.append(par[pw[-1]])
                    cyc = pu[::-1] + pw[:-1]
                    if len(set(cyc)) == len(cyc) >= 3:
                        found.add(tuple(cyc))
    return found

def run(mode, n, g, out):
    idx, E, cls = static(n)
    pairs = {i: p for p, i in idx.items()}
    s = Cadical195(bootstrap_with=cls)
    ck = open(f"{out}/ckpt.txt", "w"); mf = open(f"{out}/models.txt", "w") if mode == "enum" else None
    t0, it, nblk, nmod = time.time(), 0, 0, 0
    model_edges = None
    while s.solve():
        it += 1
        m = s.get_model()
        edges = [pairs[v] for v in m if v > 0 and v in pairs]
        nb = {v: [] for v in range(n)}
        for u, v in edges: nb[u].append(v); nb[v].append(u)
        # one AM3 clause per window of 4 consecutive neighbours (all C(deg,4) would flood early, dense models)
        over = [(v, tuple(sorted(nb[v])[i:i + 4])) for v in range(n) if len(nb[v]) > 3 for i in range(len(nb[v]) - 3)]
        if over:
            for v, S in over:
                s.add_clause([-E(v, u) for u in S])
                ck.write("deg " + " ".join(map(str, (v,) + S)) + "\n")
            continue
        cyc = short_cycles(n, edges, g)
        if cyc:
            for c in cyc:
                s.add_clause([-E(c[i], c[(i + 1) % len(c)]) for i in range(len(c))])
                ck.write(" ".join(map(str, c)) + "\n"); nblk += 1
            continue
        if mode == "cegar":
            model_edges = edges; break
        mf.write(" ".join(f"{u}-{v}" for u, v in sorted(edges)) + "\n"); nmod += 1
        s.add_clause([-E(u, v) for u, v in edges])
    ck.close()
    if mf: mf.close()
    verdict = "SAT" if model_edges else "UNSAT"
    res = {"n": n, "g": g, "mode": mode, "verdict": verdict, "iterations": it, "blocked_cycles": nblk,
           "models": nmod, "sec": round(time.time() - t0, 2), "model": model_edges}
    json.dump(res, open(f"{out}/{mode}.json", "w"))
    print(json.dumps({k: v for k, v in res.items() if k != "model"}))

def mkcnf(n, g, out, cnf):
    idx, E, cls = static(n)
    for line in open(f"{out}/ckpt.txt"):
        if line.startswith("deg"):
            v, *S = map(int, line.split()[1:])
            cls.append([-E(v, u) for u in S]); continue
        c = [int(t) for t in line.split()]
        if c: cls.append([-E(c[i], c[(i + 1) % len(c)]) for i in range(len(c))])
    try:
        for line in open(f"{out}/models.txt"):
            es = [tuple(map(int, t.split("-"))) for t in line.split()]
            cls.append([-E(u, v) for u, v in es])
    except FileNotFoundError:
        pass
    with open(cnf, "w") as f:
        f.write(f"p cnf {len(idx)} {len(cls)}\n")
        for c in cls: f.write(" ".join(map(str, c)) + " 0\n")
    print(f"n={n} g={g}: {len(idx)} vars, {len(cls)} clauses -> {cnf}")

if __name__ == "__main__":
    mode, n, g, out = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    if mode == "mkcnf": mkcnf(n, g, out, sys.argv[5])
    else: run(mode, n, g, out)
