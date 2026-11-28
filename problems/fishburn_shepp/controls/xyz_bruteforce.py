#!/usr/bin/env python3
"""Independent brute-force check of the Lean statement `FishburnShepp.fishburn_shepp`, from its definitions:
linear extensions = bijections sigma: P -> {0..n-1} with a < b => sigma(a) < sigma(b). For every partial order on
n <= N points (all relations, transitively closed) and every triple (x, y, z) of points (repeats allowed, as in the
Lean statement), check  e_A * e_B <= e * e_AB.  Also checks the REVERSED inequality fails somewhere (so the statement
is not vacuous / not an identity) and a planted wrong counter (sigma(x) > sigma(y)) is caught.
Usage: python3 -I controls/xyz_bruteforce.py [N]   (default 4)."""
import itertools, sys

def posets(n):
    pairs = [(a, b) for a in range(n) for b in range(n) if a != b]
    seen = set()
    for mask in range(1 << len(pairs)):
        rel = {pairs[i] for i in range(len(pairs)) if mask >> i & 1}
        if any((b, a) in rel for (a, b) in rel):
            continue
        if any((a, c) not in rel for (a, b) in rel for (b2, c) in rel if b == b2 and a != c):
            continue
        key = frozenset(rel)
        if key not in seen:
            seen.add(key)
            yield rel

def exts(n, rel):
    return [s for s in itertools.permutations(range(n)) if all(s[a] < s[b] for (a, b) in rel)]

def check(N, lt=lambda s, a, b: s[a] < s[b]):
    total = viol = rev_fail = 0
    for n in range(1, N + 1):
        for rel in posets(n):
            E = exts(n, rel)
            for x, y, z in itertools.product(range(n), repeat=3):
                e = len(E)
                eA = sum(lt(s, x, y) for s in E)
                eB = sum(lt(s, x, z) for s in E)
                eAB = sum(lt(s, x, y) and lt(s, x, z) for s in E)
                total += 1
                if eA * eB > e * eAB:
                    viol += 1
                if e * eAB > eA * eB:
                    rev_fail += 1
    return total, viol, rev_fail

N = int(sys.argv[1]) if len(sys.argv) > 1 else 4
total, viol, rev = check(N)
print(f"real: {total} (poset, x, y, z) cases n<=N={N}; violations {viol}; reversed inequality false in {rev}")
def planted_check(N):
    v = 0
    for n in range(1, N + 1):
        for rel in posets(n):
            E = exts(n, rel)
            for x, y, z in itertools.product(range(n), repeat=3):
                e = len(E); eA = sum(s[x] < s[y] for s in E); eB = sum(s[x] > s[z] for s in E)
                eAB = sum(s[x] < s[y] and s[x] > s[z] for s in E)
                v += eA * eB > e * eAB
    return v
pv = planted_check(N)
print(f"planted (B event flipped to sigma(x) > sigma(z)): violations {pv}")
ok = viol == 0 and rev > 0 and pv > 0
print("PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
