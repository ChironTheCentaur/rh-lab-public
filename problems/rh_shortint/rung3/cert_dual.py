"""Certified UPPER bound for CMS's C+(A) (arXiv 1708.04122 eq. (1.3)) from one explicit dual function G.

Weak duality (proof in RESULT.md): if G^ is even, real, in L^1, G^ = 1 on [-1,1], 1-A <= G^ <= 1 on |t|>1, then
C+(A) <= sup_x |G(x)|.
G^: piecewise linear, knots t_j = j h with values v_j (0 <= j < N), G^(N h) = 0, so
    G(x) = sinc(pi h x)^2 P(x),  P(x) = h v_0 + 2h sum_{j>=1} v_j cos(2 pi j h x).
Checks, all exact: 1/h integer; v_j = 1 for j h <= 1; 1-A <= v_j <= 1 for all j (so the linear interpolant, and its
last segment to 0, stays in [1-A, 1] because A >= 1).
sup|G|: on [0, X], X = (K - 1/2)/h, cells of width w: degree-n Chebyshev interpolant (Arb values, exact rational
coefficients), interpolation error by Bernstein |G^(k)| <= (2 pi N h)^k S, S = int|G^| >= sup|G|; max |p| on the cell
from the Arb-isolated real roots of p' plus the endpoints. For x >= X: |G| <= S_P/(pi h x)^2 <= S_P/(pi (K - 1/2))^2,
S_P = h|v_0| + 2h sum|v_j| >= sup|P|.
Usage: python3 -I cert_dual.py g.json CLAIM [K] [w] [n]   exits 0 iff the certified sup|G| <= CLAIM.
"""
import json, os, sys
from fractions import Fraction
from flint import arb, acb, ctx, fmpq, fmpq_poly

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'rung1'))
from cert import qa, to_q, cheb_to_power, evalq, P_acb  # noqa: E402

ctx.prec = 160


def poly_absmax(p):
    """upper bound for max_{[-1,1]} |p| (p exact rational), or None if critical points are ambiguous"""
    pts = [arb(-1), arb(1)]
    d = p.derivative()
    num = d.numer()
    if num.degree() >= 1:
        if num.gcd(num.derivative()).degree() > 0:
            return None
        for r, mult in num.complex_roots():
            if r.imag != 0:
                if r.imag.contains(0):
                    return None
                continue
            x = r.real
            if x < -1 or x > 1:
                continue
            pts.append(x)   # a ball overlapping +-1 is harmless: evaluating there still bounds |p| near it
    return max((abs(evalq(p, x)).upper() for x in pts), key=to_q)   # .upper() is an exact point: exact compare


def cell_max(fun, a, b, n, sigma, S, depth=0):
    mid, rad = (a + b) / 2, (b - a) / 2
    th = [acb.pi() * (2 * k + 1) / (2 * (n + 1)) for k in range(n + 1)]
    xs = [qa(mid) + qa(rad) * t.cos() for t in th]
    fv = [fun(x) for x in xs]
    c = []
    for m in range(n + 1):
        cm = sum((fv[k] * (m * th[k]).cos() for k in range(n + 1)), acb(0)) * 2 / (n + 1)
        if m == 0:
            cm = cm / 2
        c.append(cm.real)
    cq = [to_q(cm) for cm in c]
    delta = sum(((c[m] - qa(cq[m]).real).abs_upper() for m in range(n + 1)), arb(0))
    rada = qa(rad).real
    fact = arb(1)
    for k in range(2, n + 2):
        fact *= k
    eps = (sigma ** (n + 1)) * S * rada ** (n + 1) / (arb(2) ** n * fact)
    mx = poly_absmax(cheb_to_power(cq))
    if mx is None:
        if depth > 6:
            raise RuntimeError(f"ambiguous critical points at [{a},{b}]")
        return max(cell_max(fun, a, mid, n, sigma, S, depth + 1), cell_max(fun, mid, b, n, sigma, S, depth + 1),
                   key=to_q)
    return (mx + eps + delta).upper()


def main():
    d = json.load(open(sys.argv[1]))
    claim = Fraction(sys.argv[2])
    K = int(sys.argv[3]) if len(sys.argv) > 3 else 10
    w = Fraction(sys.argv[4]) if len(sys.argv) > 4 else Fraction(1, 8)
    n = int(sys.argv[5]) if len(sys.argv) > 5 else 30
    A, h = Fraction(d['A']), Fraction(d['h'])
    v = [Fraction(t) for t in d['v']]
    N = len(v)
    assert A >= 1 and (1 / h).denominator == 1 and K >= 1
    j1 = int(1 / h)
    assert N > j1 and all(v[j] == 1 for j in range(j1 + 1)), "G^ must be 1 on [-1,1]"
    assert all(1 - A <= t <= 1 for t in v), "G^ must lie in [1-A, 1]"
    S = h * abs(v[0]) + 2 * h * sum(abs(t) for t in v[1:])
    Sa = qa(S).real
    sigma = (2 * acb.pi() * qa(N * h)).real
    hh = qa(h); pi = acb.pi()

    def G(x):
        return ((pi * hh * x).sinc() ** 2 * P_acb(x, h, v)).real

    X = Fraction(2 * K - 1, 2) / h
    best = arb(0); arg = None
    k = 0
    while k * w < X:
        lo, hi = k * w, min((k + 1) * w, X)
        m = cell_max(G, lo, hi, n, sigma, Sa)
        if to_q(m) > to_q(best):     # m is an exact point (.upper()), so this comparison is exact
            best, arg = m, lo
        k += 1
    tail = (Sa / (pi.real * (arb(2 * K - 1) / 2)) ** 2).upper()
    sup = best if to_q(best) >= to_q(tail) else tail
    ok = bool(sup <= arb(claim.numerator) / claim.denominator)
    print(f"file={sys.argv[1]} A={A} h={h} N={N} K={K} w={w} n={n}")
    print(f"G^ checks: =1 on [-1,1], in [1-A,1]: OK;  int|G^| = {float(S):.6f}")
    print(f"sup_[0,X] |G| <= {best.str(12)} (largest cell starts at x={arg}),  tail sup <= {tail.str(6)}")
    print(f"C+({A}) <= sup|G| <= {sup.str(12)};  so the CMS method's constant 1/C+ >= {(1 / sup).lower().str(10)}")
    print(f"claim sup|G| <= {claim} ({float(claim)}): {'PASS' if ok else 'FAIL'}")
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()
