"""Axiom census of a lean4export 3.x ndjson, by name COMPONENTS (each line parsed as JSON, keys not position).
Usage: census.py EXPORT [--require NAME ...]. PASS iff >=1 declaration, every axiom in {propext, Classical.choice,
Quot.sound} by components, every required name declared. Prints sha256 of bytes read."""
import hashlib, json, sys
path = sys.argv[1]; req = [a for a in sys.argv[2:] if a != "--require"]
STD = {("propext",), ("Classical", "choice"), ("Quot", "sound")}
names = {0: ()}; axioms = []; declared = set(); h = hashlib.sha256(); ndecl = 0
KINDS = ("axiom", "thm", "def", "opaque", "quot", "inductive")
with open(path, "rb") as f:
    for raw in f:
        h.update(raw); o = json.loads(raw)
        if "in" in o:
            if "str" in o: names[o["in"]] = names[o["str"]["pre"]] + (o["str"]["str"],)
            else: names[o["in"]] = names[o["num"]["pre"]] + (o["num"]["i"],)
            continue
        for k in KINDS:
            if k in o:
                v = o[k]
                if k == "inductive":
                    for t in v.get("types", []): declared.add(names[t["name"]]); ndecl += 1
                    for c in v.get("ctors", []): declared.add(names[c["name"]]); ndecl += 1
                    for r in v.get("recs", []): declared.add(names[r["name"]]); ndecl += 1
                elif k == "quot":
                    ndecl += 1
                else:
                    nm = names[v["name"]]; declared.add(nm); ndecl += 1
                    if k == "axiom": axioms.append(nm)
ok = ndecl > 0
print("sha256", h.hexdigest()); print("declarations", ndecl)
for a in axioms:
    good = a in STD; ok &= good; print("axiom", json.dumps(list(a)), "ok" if good else "NOT PERMITTED")
for r in req:
    have = tuple(r.split(".")) in declared; ok &= have; print("required", r, "declared" if have else "MISSING")
print("CENSUS VERDICT:", "PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
