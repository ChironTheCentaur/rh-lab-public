#!/usr/bin/env python3
"""compare.py A.tsv B.tsv [--roots-only]: pair two Dump.lean closures on the constant NAME (carried in the data).
Prints constants only in A, only in B, and in both with a different hash (type, + value for defs). Exit 0 iff the
closures are identical (same name set, every hash equal); 1 otherwise. Rows: name, root|dep, kind, #levels, h1, h2."""
import sys
def load(p):
    d = {}
    for l in open(p, encoding="utf-8"):
        l = l.rstrip("\n")
        if not l: continue
        f = l.split("\t"); assert len(f) == 6, l
        assert f[0] not in d, f"duplicate {f[0]} in {p}"
        d[f[0]] = f[1:]
    return d
a, b = load(sys.argv[1]), load(sys.argv[2])
onlyA, onlyB = sorted(a.keys() - b.keys()), sorted(b.keys() - a.keys())
both = a.keys() & b.keys()
diff = sorted(n for n in both if a[n][1:] != b[n][1:])
for n in onlyA: print(f"ONLY_A\t{n}\t{a[n][0]}\t{a[n][1]}")
for n in onlyB: print(f"ONLY_B\t{n}\t{b[n][0]}\t{b[n][1]}")
for n in diff: print(f"DIFF\t{n}\t{a[n][0]}\t{a[n][1]}\t|\t{b[n][1]}")
rootsA = {n for n in a if a[n][0] == "root"}; rootsB = {n for n in b if b[n][0] == "root"}
print(f"SUMMARY A={len(a)} B={len(b)} common={len(both)} onlyA={len(onlyA)} onlyB={len(onlyB)} diff={len(diff)} "
      f"rootsA={len(rootsA)} rootsB={len(rootsB)} rootsEqualSet={rootsA == rootsB} "
      f"rootDiff={sum(1 for n in diff if n in rootsA)}")
sys.exit(0 if not onlyA and not onlyB and not diff else 1)
