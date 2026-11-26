"""Attack check_models.py: the pristine models file must give MODELS OK; each mutant must not.
Mutants: one edge of the first model rewired (u-v, x-y -> u-x, v-y, still cubic), the first model duplicated,
a model relabelled onto vertex n (off the vertex range), and a model of the wrong cage.
Usage: python3 attack_models.py NAME models.txt OTHER_NAME"""
import sys, os, subprocess, tempfile
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, HERE); import cages
name, path, other = sys.argv[1:4]
L = open(path).read().splitlines()
def run(lines):
    with tempfile.NamedTemporaryFile("w", delete=False) as f: f.write("\n".join(lines) + "\n")
    r = subprocess.run([sys.executable, os.path.join(HERE, "check_models.py"), name, f.name], capture_output=True, text=True)
    os.unlink(f.name); return "MODELS OK" in r.stdout
es = [tuple(map(int, t.split("-"))) for t in L[0].split()]
(u, v), (x, y) = es[0], next(e for e in es if not set(e) & {es[0][0], es[0][1]} and (min(es[0][0], e[0]), max(es[0][0], e[0])) not in es and (min(es[0][1], e[1]), max(es[0][1], e[1])) not in es)
rew = [e for e in es if e not in ((u, v), (x, y))] + [tuple(sorted((u, x))), tuple(sorted((v, y)))]
n = max(max(e) for e in es) + 1
on, oE = cages.CAGES[other][0]()
muts = {"edge rewired": [" ".join(f"{a}-{b}" for a, b in sorted(rew))] + L[1:],
        "duplicate model": L + [L[0]],
        "vertex n used": [L[0].replace(f"-{n - 1}", f"-{n}", 1)] + L[1:],
        f"a {other} graph": [" ".join(f"{a}-{b}" for a, b in oE)] + L[1:]}
bad = 0; ok = run(L); print(f"pristine: {'MODELS OK' if ok else 'UNEXPECTED FAIL'}"); bad += not ok
for k, m in muts.items():
    ok = run(m); print(f"{k}: {'MISSED' if ok else 'caught'}"); bad += ok
print("ATTACK PASS" if bad == 0 else "ATTACK FAIL")
