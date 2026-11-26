"""Attack lrat_check.py on a certificate proof (copied from problems/erdos64_f4_n30/controls): every mutant must print FAILED (no 's VERIFIED').
Mutants at 4 depths (lemmas at 20%, 50%, 80%, and the last lemma before the empty clause):
flip a literal, drop a literal, drop a hint, inject a negative (RAT) hint; plus the empty clause with its last
hint removed, the proof truncated before the empty clause, and one input clause of the CNF with a literal flipped
(an input used as a hint). The pristine pair must verify.
Usage: python3 attack_lrat.py piece.cnf piece.lrat"""
import sys, os, subprocess, tempfile
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
cnf, prf = sys.argv[1:3]
L = open(prf).read().splitlines()
add = [i for i, l in enumerate(L) if l.split() and l.split()[1] != "d"]
empty = next(i for i in add if L[i].split()[1] == "0")
def parts(l):
    t = l.split(); i = t.index("0", 1)
    return t[0], t[1:i], t[i + 1:-1]
def mk(cid, cl, hints): return " ".join([cid] + cl + ["0"] + hints + ["0"])
def check(lines, cnf_path=cnf):
    with tempfile.NamedTemporaryFile("w", suffix=".lrat", delete=False, dir="/home/user/work") as f:
        f.write("\n".join(lines) + "\n")
    r = subprocess.run([sys.executable, os.path.join(HERE, "lrat_check.py"), cnf_path, f.name], capture_output=True, text=True)
    os.unlink(f.name)
    return "s VERIFIED" in r.stdout.splitlines(), r.stdout.strip().splitlines()[-1][:70]
nonempty = [i for i in add if i < empty and len(parts(L[i])[1]) >= 2 and len(parts(L[i])[2]) >= 2]
depth = {"20%": nonempty[len(nonempty) // 5], "50%": nonempty[len(nonempty) // 2], "80%": nonempty[4 * len(nonempty) // 5], "last": nonempty[-1]}
muts = {}
for dn, i in depth.items():
    cid, cl, h = parts(L[i])
    muts[f"{dn}: flip literal"] = L[:i] + [mk(cid, [str(-int(cl[0]))] + cl[1:], h)] + L[i + 1:]
    muts[f"{dn}: drop literal"] = L[:i] + [mk(cid, cl[1:], h)] + L[i + 1:]
    muts[f"{dn}: drop hint"] = L[:i] + [mk(cid, cl, h[:-1])] + L[i + 1:]
    muts[f"{dn}: negative hint"] = L[:i] + [mk(cid, cl, h[:-1] + [str(-int(h[-1]))])] + L[i + 1:]
cid, cl, h = parts(L[empty])
muts["empty clause: drop last hint"] = L[:empty] + [mk(cid, cl, h[:-1])] + L[empty + 1:]
muts["truncated before empty clause"] = L[:empty]
bad = 0
ok, last = check(L); bad += not ok; print(f"pristine: {last}  {'ok' if ok else 'UNEXPECTED'}")
for name, lines in muts.items():
    ok, last = check(lines); bad += ok; print(f"{name}: {last}  {'MISSED' if ok else 'caught'}")
# input clause flipped: take the first input-clause id used as a hint by the empty clause chain's last lemma
ninput = sum(1 for l in open(cnf) if l[0] not in "cp" and l.strip())
used = sorted({int(x) for i in add for x in parts(L[i])[2] if 0 < int(x) <= ninput})
target = used[len(used) // 2]
with tempfile.NamedTemporaryFile("w", suffix=".cnf", delete=False, dir="/home/user/work") as f:
    k = 0
    for l in open(cnf):
        if l[0] not in "cp" and l.strip():
            k += 1
            if k == target:
                t = l.split(); t[0] = str(-int(t[0])); l = " ".join(t) + "\n"
        f.write(l)
ok, last = check(L, f.name); os.unlink(f.name); bad += ok
print(f"input clause {target} flipped: {last}  {'MISSED' if ok else 'caught'}")
print(f"mutants={len(muts) + 1} problems={bad}")
print("ATTACK PASS" if bad == 0 else "ATTACK FAIL")
