#!/usr/bin/env python3
"""Exact and 60-digit checks of Sprang Lemmas 1.4 (corrected) and 1.5 -- provenance and paper checks for rung R4.

    python3 -I controls/sprangL15_examples.py [--self-test]

Coefficients a_{i,k} of R_n^{(D)} come from controls/sprangR_examples.py (exact Fractions, Taylor coefficients;
independent of the Lean proofs). For each (D, n, s) in CASES (s odd, nD even, s >= 3D) and each j in 1..D:
  l14       d_n^s sum_i a_{i,k}/(l+j/D)^i in Z for every k <= n, l <= k (`sprang_lemma14`)
  a1        a_1 = sum_k a_{1,k} = 0 (`coefSum_one_eq_zero`)
  even      a_i = 0 for even i (`coefSum_even_eq_zero`)
  int_ai    d_n^{s-i} a_i in Z (`isZ_coefSum`)
  int_a0    d_n^s a_0 in Z, a_0 = -sum_{i,k} sum_{l=0}^{k} a_{i,k}/(l+j/D)^i (`isZ_sprangA0`)
  series    sum_{m>=1} R(m+j/D) (direct, 60 digits, M terms) equals sum_{i odd >= 3} a_i zeta(i, j/D) + a_0
            (Hurwitz zeta by Euler-Maclaurin) to within the tail bound 2 R(M) M/(e-1) + 1e-30, e = deg den - deg num,
            and that bound is < 1e-18 (`sprang_lemma15`)
  lean      the Lean example values `exR_coefSum3` (-60) and `exR_sprangA0` (1731/24) in BallRivoalFC/SprangL15.lean
            equal the computed ones for (D, n, s, j) = (1, 2, 3, 1)
--self-test: flips the sign of a_0, lets the l-sum in a_0 run to n instead of k, and corrupts the Lean a_0 value;
each must be reported.
"""
import math, pathlib, re, sys
from decimal import Decimal as Dec, getcontext
from fractions import Fraction as F

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from sprangR_examples import coeffs, dn  # noqa: E402

LEAN = HERE.parent / "BallRivoalFC" / "SprangL15.lean"
CASES = [(1, 2, 3), (1, 2, 5), (1, 4, 3), (2, 1, 7), (2, 2, 7), (3, 2, 9)]
getcontext().prec = 60
M = 100000    # direct terms of the R-series
NH = 3000     # direct terms of each Hurwitz series before Euler-Maclaurin
BERN = [F(1, 6), F(-1, 30), F(1, 42), F(-1, 30), F(5, 66)]


def dec(q):
    return Dec(q.numerator) / Dec(q.denominator)


def hurwitz(i, alpha):
    a = dec(alpha)
    tot = sum((Dec(m) + a) ** (-i) for m in range(NH))
    x = Dec(NH) + a
    tot += x ** (1 - i) / (i - 1) + x ** (-i) / 2
    for kk, b in enumerate(BERN, start=1):
        r = 2 * kk - 1
        rising = math.prod(range(i, i + r))
        tot += dec(b / math.factorial(2 * kk)) * rising * x ** (-i - r)
    return tot


def R_dec(D, n, s, t):
    C = Dec(D) ** (6 * (D - 1) * n) * Dec(math.factorial(n)) ** (s - (3 * D - 1))
    num = C
    for j in range(3 * D * n + 1):
        num *= t - n + Dec(j) / D
    den = Dec(1)
    for j in range(n + 1):
        den *= (t + j) ** (s + 1)
    return num / den


def a0_of(a, D, n, s, j, lrange="k", sign=-1):
    return sign * sum(a[(i, k)] / (l + F(j, D)) ** i for i in range(1, s + 1) for k in range(n + 1)
                      for l in range((k if lrange == "k" else n) + 1))


def check(D, n, s, j, a0_sign=-1, lrange="k"):
    a, d = coeffs(D, n, s), dn(n)
    al = F(j, D)
    ai = {i: sum(a[(i, k)] for k in range(n + 1)) for i in range(1, s + 1)}
    a0 = a0_of(a, D, n, s, j, lrange, a0_sign)
    o = {}
    o["l14"] = all((F(d) ** s * sum(a[(i, k)] / (l + al) ** i for i in range(1, s + 1))).denominator == 1
                   for k in range(n + 1) for l in range(k + 1))
    o["a1"] = ai[1] == 0
    o["even"] = all(ai[i] == 0 for i in ai if i % 2 == 0)
    o["int_ai"] = all((F(d) ** (s - i) * ai[i]).denominator == 1 for i in ai)
    o["int_a0"] = (F(d) ** s * a0).denominator == 1
    series = sum(R_dec(D, n, s, Dec(m) + dec(al)) for m in range(1, M + 1))
    # tail: |R(t)| <= C' t^{-e}, e = (n+1)(s+1) - (3Dn+1); bounded crudely by |R(M)| * M / (e-1) * 2
    e = (n + 1) * (s + 1) - (3 * D * n + 1)
    tail = abs(R_dec(D, n, s, Dec(M) + dec(al))) * M / (e - 1) * 2
    form = sum(dec(ai[i]) * hurwitz(i, al) for i in ai if i >= 3 and i % 2 == 1) + dec(a0)
    o["series"] = abs(series - form) < tail + Dec("1e-30") and tail < Dec("1e-18")
    o["_gap"], o["_tail"] = abs(series - form), tail
    o["_a0"], o["_ai"] = a0, ai
    return o


def lean_values(text):
    m1 = re.search(r"theorem exR_coefSum3 : coefSum 2 exR 3 = (-?\d+) :=", text)
    m2 = re.search(r"theorem exR_sprangA0 : sprangA0 1 2 3 1 exR = (\d+) / (\d+) :=", text)
    if not (m1 and m2):
        raise SystemExit(f"example values not found in {LEAN}")
    return F(int(m1.group(1))), F(int(m2.group(1)), int(m2.group(2)))


def run(text, a0_sign=-1, lrange="k"):
    ok, lines = True, []
    for (D, n, s) in CASES:
        for j in range(1, D + 1):
            o = check(D, n, s, j, a0_sign, lrange)
            good = all(o[k] for k in ("l14", "a1", "even", "int_ai", "int_a0", "series"))
            ok &= good
            lines.append(f"D={D} n={n} s={s} j={j}: " + " ".join(f"{k}={o[k]}" for k in
                         ("l14", "a1", "even", "int_ai", "int_a0", "series")) +
                         f" |series-form|={o['_gap']:.2E} tail<={o['_tail']:.1E} a0={o['_a0']} -> {'OK' if good else 'FAIL'}")
    c3, a0 = lean_values(text)
    o = check(1, 2, 3, 1, a0_sign, lrange)
    g = (c3 == o["_ai"][3]) and (a0 == o["_a0"])
    ok &= g
    lines.append(("OK   " if g else "FAIL ") + f"lean example: a_3 lean {c3} computed {o['_ai'][3]}, "
                 f"a_0 lean {a0} computed {o['_a0']}")
    return ok, lines


def main():
    text = LEAN.read_text()
    if "--self-test" in sys.argv:
        caught = set()
        if not run(text, a0_sign=1)[0]:
            caught.add("a0 sign")
        if not run(text, lrange="n")[0]:
            caught.add("a0 l-range n")
        t2 = text.replace("sprangA0 1 2 3 1 exR = 1731 / 24", "sprangA0 1 2 3 1 exR = 1732 / 24", 1)
        assert t2 != text
        if not run(t2)[0]:
            caught.add("lean a0 value")
        want = {"a0 sign", "a0 l-range n", "lean a0 value"}
        print(f"self-test: caught {sorted(caught)} of {sorted(want)}")
        sys.exit(0 if caught == want else 1)
    ok, lines = run(text)
    print("\n".join(lines))
    print("PASS" if ok else "FAIL")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
