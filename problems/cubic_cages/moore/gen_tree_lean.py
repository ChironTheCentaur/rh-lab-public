#!/usr/bin/env python3
"""Generate the 22-case vertex and walk tables of GraphClassics/MooreTree22.lean.

BFS labels of the depth-3 cubic tree: 0 root; 1+i (i<3); 4+2i+j (j<2); 10+4i+2j+k (k<2).
The parent of label v >= 1 is 0 if v <= 3 else 1 + (v-4)//2, which is the `par` used by the search.
Prints Lean source on stdout; self-test asserts the labelling matches `par`.
"""
def labels():
    out = [(0, "r", "Walk.nil")]
    for i in range(3):
        out.append((1 + i, f"a {i}", f"W1 {i}"))
    for i in range(3):
        for j in range(2):
            out.append((4 + 2 * i + j, f"b {i} {j}", f"W2 {i} {j}"))
    for i in range(3):
        for j in range(2):
            for k in range(2):
                out.append((10 + 4 * i + 2 * j + k, f"c {i} {j} {k}", f"W3 {i} {j} {k}"))
    return sorted(out)

def par(v):
    return 0 if v <= 3 else 1 + (v - 4) // 2

def selftest():
    L = labels()
    assert [v for v, _, _ in L] == list(range(22))
    name = {v: n for v, n, _ in L}
    for v, n, _ in L[1:]:
        p = name[par(v)].split()
        assert n.split()[1:-1] == p[1:], (v, n, p)
    print("-- selftest: 22 labels, parent of every label matches par")

if __name__ == "__main__":
    selftest()
    L = labels()
    print("  match t with")
    for v, n, _ in L:
        print(f"  | ⟨{v}, _⟩ => {n}")
    print("  match t with")
    for v, _, w in L:
        print(f"  | ⟨{v}, _⟩ => {w}")
