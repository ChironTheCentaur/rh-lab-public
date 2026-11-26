"""Attack validate_cnf.py: each mutant CNF must be reported INVALID, the pristine one VALID.
Mutants: a real (g)-cycle as a clause (too long to be sound), an open path of g-1 edges, an AL3 clause with
one literal dropped, an AM3 clause on edges at two different vertices, a BFS clause with a literal changed,
an all-negative clause equal to a full cubic edge set not in the models file (fake BLK), and the header off by one.
Usage: python3 attack_validate.py N G cert.cnf"""
import sys, os, subprocess, tempfile
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
n, g, cnf = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
pairs = [(u, v) for u in range(n) for v in range(u + 1, n)]
var = {p: i + 1 for i, p in enumerate(pairs)}
e = lambda u, v: var[(min(u, v), max(u, v))]
head, *body = [l for l in open(cnf) if l[0] != "c" and l.strip()]
def run(lines, hdr=None):
    with tempfile.NamedTemporaryFile("w", suffix=".cnf", delete=False) as f:
        f.write(hdr or f"p cnf {len(pairs)} {len(lines)}\n"); f.writelines(lines)
    r = subprocess.run([sys.executable, os.path.join(HERE, "validate_cnf.py"), str(n), str(g), f.name], capture_output=True, text=True)
    os.unlink(f.name)
    return r.stdout.strip().splitlines()[-1]
cl = lambda lits: " ".join(map(str, lits)) + " 0\n"
al3 = next(l for l in body if all(int(x) > 0 for x in l.split()[:-1]) and len(l.split()) - 1 == n - 3)
bfs13 = next(l for l in body if l.split()[0].startswith("-") and len(l.split()) > 3 and any(not x.startswith("-") for x in l.split()[:-1]))
t = bfs13.split(); j = next(i for i, x in enumerate(t[:-1]) if not x.startswith("-")); t[j] = str(int(t[j]) % len(pairs) + 1)
muts = {
 f"C{g} clause": cl([-e(i, (i + 1) % g) for i in range(g)]),
 f"open path of {g - 1} edges": cl([-e(i, i + 1) for i in range(g - 1)]),
 "AL3 minus one literal": " ".join(al3.split()[1:]) + "\n",
 "AM3 across two vertices": cl([-e(0, 5), -e(0, 6), -e(0, 7), -e(1, 8)]),
 "BFS clause altered": " ".join(t) + "\n",
 "fake BLK (prism-like cubic edge set)": cl(sorted({-e(i, (i + 1) % n) for i in range(n)} | {-e(i, i + n // 2) for i in range(n // 2)})),
}
bad = 0
r = run(body); print(f"pristine: {r}"); bad += r != "VALID"
for k, m in muts.items():
    r = run(body + [m]); print(f"{k}: {r}  {'caught' if r == 'INVALID' else 'MISSED'}"); bad += r != "INVALID"
r = run(body, f"p cnf {len(pairs)} {len(body) + 1}\n"); print(f"header off by one: {r}  {'caught' if r == 'INVALID' else 'MISSED'}"); bad += r != "INVALID"
print("ATTACK PASS" if bad == 0 else "ATTACK FAIL")
