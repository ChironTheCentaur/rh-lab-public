"""Minimal independent LRAT checker (RUP hints only; any RAT/negative hint is rejected;
a hint clause already satisfied under the negated lemma is skipped, which is sound).
Usage: python3 lrat_check.py file.cnf file.lrat   -> prints 's VERIFIED' and exits 0 iff the
proof derives the empty clause and every step checks."""
import sys
cnf, prf = sys.argv[1], sys.argv[2]
db = {}; k = 0
for line in open(cnf):
    if line[0] in "cp" or not line.strip(): continue
    lits = [int(t) for t in line.split()]
    k += 1; db[k] = lits[:-1]
def fail(msg): print("FAILED:", msg); sys.exit(1)
empty = False; steps = 0; satisfied_hints = 0
for line in open(prf):
    t = line.split()
    if not t or t[0] == "c": continue
    cid = int(t[0])
    if t[1] == "d":
        for x in t[2:-1]: db.pop(int(x), None)
        continue
    i = t.index("0", 1)
    clause = [int(x) for x in t[1:i]]
    hints = [int(x) for x in t[i + 1:-1]]
    if t[-1] != "0": fail(f"line for {cid} not 0-terminated")
    if cid in db: fail(f"id {cid} reused")
    asg = {-l: True for l in clause}  # literal -> true
    asg.update({l: False for l in clause})
    conflict = False
    for h in hints:
        if h < 0: fail(f"RAT hint in {cid}")
        c = db.get(h)
        if c is None: fail(f"step {cid}: hint {h} not in database")
        unassigned = None; nun = 0
        for l in c:
            v = asg.get(l)
            if v is True: break
            if v is None: nun += 1; unassigned = l
        else:
            if nun == 0: conflict = True; break
            if nun == 1: asg[unassigned] = True; asg[-unassigned] = False; continue
            fail(f"step {cid}: hint {h} not unit")
        satisfied_hints += 1  # contributes nothing; skipping it is sound
    if not conflict: fail(f"step {cid}: no conflict")
    db[cid] = clause; steps += 1
    if not clause: empty = True; break
print(f"{steps} lemmas checked ({satisfied_hints} satisfied hints skipped); empty clause {'derived' if empty else 'NOT derived'}")
if not empty: fail("no empty clause")
print("s VERIFIED")
