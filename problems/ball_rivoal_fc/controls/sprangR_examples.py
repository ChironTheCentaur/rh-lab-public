#!/usr/bin/env python3
"""Exact (stdlib Fraction) partial fractions of Sprang's R_n^{(D)} -- provenance and paper checks for rung R3.

    python3 -I controls/sprangR_examples.py [--self-test]

R_n^{(D)}(t) = D^{6(D-1)n} (n!)^{s-(3D-1)} prod_{j=0}^{3Dn} (t-n+j/D) / prod_{j=0}^{n} (t+j)^{s+1}   (Sprang p. 3).
Coefficients a_{i,k} (1 <= i <= s+1) are the Taylor coefficients of R(t)(t+k)^{s+1} at t = -k.

Checks, each over every (D, n, s) in CASES:
  level      a_{s+1,k} = 0 for all k (level s, as `isPF_sprangR`)
  integral   d_n^{s-i} a_{i,k} in Z (Lemma 1.3)
  sym_gen    a_{i,k} = (-1)^{3Dn+1+(n+1)(s+1)} (-1)^i a_{i,n-k} (`sprang_lemma13_symm`)
  sym_print  Sprang's printed sign (-1)^{i-1}(-1)^{nD}: must hold for odd s; the set of cases where it fails is printed
  l14        Lemma 1.4 as printed, d_n^s sum_i a_{i,k}/(l+j/D)^i in Z for k,l <= n, 1 <= j <= D: the failing triples
             (k, j, l) are printed; the claim of the R3 docstring is that they are non-empty (the printed lemma is
             false) and contained in {(0, j, n) : 1 <= j <= D}, so every l <= k passes (the range Lemma 1.5 uses)
  lean       the tables `exR` (D=1,n=2,s=3) and `exR2` (D=2,n=1,s=6) in BallRivoalFC/SprangR.lean equal the computed
             ones (pairs keyed on (i, k), key sets compared first)
--self-test changes one coefficient of each Lean table and one sign, and requires each to be reported.
"""
import math, pathlib, re, sys
from fractions import Fraction as F

HERE = pathlib.Path(__file__).resolve().parent.parent
LEAN = HERE / "BallRivoalFC" / "SprangR.lean"
CASES = [(1, 1, 3), (1, 2, 3), (1, 3, 4), (2, 1, 6), (2, 1, 7), (2, 2, 6), (2, 2, 7), (3, 1, 9), (3, 2, 9), (3, 2, 10)]


def pmul(p, q):
    r = [F(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i + j] += a * b
    return r


def series_inv_linear_pow(c, e, order):
    """Power series of (u + c)^{-e} in u up to u^order (c != 0)."""
    # (u+c)^{-e} = c^{-e} sum_m binom(-e, m) (u/c)^m
    out, b = [], F(1)
    for m in range(order + 1):
        out.append(b / F(c) ** (e + m))
        b = b * (-e - m) / (m + 1)
    return out


def coeffs(D, n, s):
    m = s + 1
    C = F(D) ** (6 * (D - 1) * n) * F(math.factorial(n)) ** (s - (3 * D - 1))
    a = {}
    for k in range(n + 1):
        # numerator at t = -k + u
        N = [C]
        for j in range(3 * D * n + 1):
            N = pmul(N, [F(-k - n) + F(j, D), F(1)])
        S = [F(1)] + [F(0)] * m
        for j in range(n + 1):
            if j != k:
                S = pmul(S, series_inv_linear_pow(j - k, m, m))[: m + 1]
        G = pmul(N, S)[: m + 1] + [F(0)] * (m + 1)
        for i in range(1, m + 1):
            a[(i, k)] = G[m - i]
    return a


def dn(n):
    return math.lcm(*range(1, n + 1)) if n >= 1 else 1


def isint(q):
    return q.denominator == 1


def check_case(D, n, s, flip_sign=False):
    a, d = coeffs(D, n, s), dn(n)
    out = {}
    out["level"] = all(a[(s + 1, k)] == 0 for k in range(n + 1))
    out["integral"] = all(isint(F(d) ** (s - i) * a[(i, k)]) for i in range(1, s + 1) for k in range(n + 1))
    eps = (-1) ** (3 * D * n + 1 + (n + 1) * (s + 1)) * (-1 if flip_sign else 1)
    out["sym_gen"] = all(a[(i, k)] == eps * (-1) ** i * a[(i, n - k)] for i in range(1, s + 1) for k in range(n + 1))
    out["sym_print"] = all(a[(i, k)] == (-1) ** (i - 1) * (-1) ** (n * D) * a[(i, n - k)]
                           for i in range(1, s + 1) for k in range(n + 1))
    out["l14_fail"] = sorted((k, j, l) for k in range(n + 1) for j in range(1, D + 1) for l in range(n + 1)
                             if not isint(F(d) ** s * sum(a[(i, k)] / (l + F(j, D)) ** i for i in range(1, s + 1))))
    return a, out


def lean_table(text, name):
    """Parse `def NAME : ℕ → ℕ → ℚ := fun i k => if i = I then (if k = K then V else ...) ...` into {(i,k): V}."""
    m = re.search(r"def " + name + r" : ℕ → ℕ → ℚ := fun i k =>\n(.*?)\n  else 0\n", text, re.S)
    if not m:
        raise SystemExit(f"table {name} not found in {LEAN}")
    tab = {}
    for blk in re.finditer(r"if i = (\d+) then \((.*?)\)\n", m.group(1) + "\n"):
        i = int(blk.group(1))
        for kv in re.finditer(r"if k = (\d+) then (-?\d+(?:/\d+)?)", blk.group(2)):
            tab[(i, int(kv.group(1)))] = F(kv.group(2))
    return tab


def lean_check(text, name, D, n, s):
    a, _ = check_case(D, n, s)
    want = {key: v for key, v in a.items() if v != 0 and key[0] <= s}
    got = lean_table(text, name)
    if set(got) != set(want):
        return False, f"{name}: key sets differ: lean-only {sorted(set(got) - set(want))}, " \
                      f"computed-only {sorted(set(want) - set(got))}"
    bad = [key for key in want if got[key] != want[key]]
    return (not bad), f"{name}: {len(want)} nonzero coefficients, mismatches {bad}"


def run(text, flip_sign=False):
    ok, lines = True, []
    for (D, n, s) in CASES:
        _, o = check_case(D, n, s, flip_sign)
        allowed = {(0, j, n) for j in range(1, D + 1)}
        good = o["level"] and o["integral"] and o["sym_gen"] and (o["sym_print"] or s % 2 == 0) \
            and o["l14_fail"] and set(o["l14_fail"]) <= allowed
        ok &= good
        lines.append(f"D={D} n={n} s={s}: level={o['level']} integral={o['integral']} sym_gen={o['sym_gen']} "
                     f"sym_print={o['sym_print']} l14_fail={o['l14_fail']} -> {'OK' if good else 'FAIL'}")
    for name, case in (("exR", (1, 2, 3)), ("exR2", (2, 1, 6))):
        g, msg = lean_check(text, name, *case)
        ok &= g
        lines.append(("OK   " if g else "FAIL ") + msg)
    return ok, lines


def main():
    text = LEAN.read_text()
    if "--self-test" in sys.argv:
        caught = set()
        t1 = text.replace("if k = 0 then 95 else", "if k = 0 then 96 else", 1)
        assert t1 != text
        if not run(t1)[0]:
            caught.add("exR coefficient")
        t2 = text.replace("if k = 0 then 1176 else", "if k = 0 then -1176 else", 1)
        assert t2 != text
        if not run(t2)[0]:
            caught.add("exR2 coefficient")
        if not run(text, flip_sign=True)[0]:
            caught.add("symmetry sign")
        want = {"exR coefficient", "exR2 coefficient", "symmetry sign"}
        print(f"self-test: caught {sorted(caught)} of {sorted(want)}")
        sys.exit(0 if caught == want else 1)
    ok, lines = run(text)
    print("\n".join(lines))
    printed_fail = [c for c in CASES if not check_case(*c)[1]["sym_print"]]
    print(f"printed symmetry sign fails at {printed_fail} (all have s even)")
    print("PASS" if ok else "FAIL")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
