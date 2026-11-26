"""Certified lower bound for CMS's C+(A) from one explicit test function (independent of lp2.py).

Definition (CMS arXiv 1708.04122 eq. (1.3)): for even continuous real F in L^1,
    C+(A) >= J(F) := (F(0) - A * int_{[-1,1]^c} F^(t)_+ dt) / ||F||_1 ,  F^(t) = int F(x) e^{-2 pi i x t} dx.
Test function: F^ even, piecewise linear, F^(j h) = u_j (0 <= j < N), F^(N h) = 0, so (hat transforms)
    F(x) = sinc(pi h x)^2 * P(x),  P(x) = h u_0 + 2h sum_{j>=1} u_j cos(2 pi j h x),  sinc z = sin z / z.
F(0) = int F^ and int F^_+ are exact rationals. ||F||_1 is bounded ABOVE rigorously:
    ||F||_1 = 2 int_0^inf |F|,  int_0^X |F| by Arb (acb.integral, real_abs), X = (K - 1/2)/h;
    tail: P and sin^2(pi h x) have period 1/h, so on [(k-1/2)/h, (k+1/2)/h]
        |F| <= sin^2(pi h x) |P(x)| / (pi (k - 1/2))^2,  and  sum_{k>=K} (k-1/2)^-2 <= 1/(K - 3/2),
    giving tail <= Q / (pi^2 (K - 3/2)),  Q = 2 int_0^{1/(2h)} sin^2(pi h y) |P(y)| dy  (Arb).
Usage: python3 -I cert.py f.json CLAIM [K]     exits 0 iff the certified lower bound is >= CLAIM.
       env CERT_PLANT_NOTAIL=1 drops the tail term (planted defect, must make the L1 control fail).
"""
import json, os, sys
from fractions import Fraction
from flint import arb, acb, ctx, fmpq, fmpq_poly

ctx.prec = 160


def load(path):
    d = json.load(open(path))
    return Fraction(d['A']), Fraction(d['h']), [Fraction(v) for v in d['u']]


def exact_parts(A, h, u):
    N = len(u)
    F0 = h * u[0] + 2 * h * sum(u[1:])
    inv = 1 / h
    assert inv.denominator == 1, "1/h must be an integer so that t = 1 is a knot"
    j1 = int(inv)
    vals = u + [Fraction(0)]
    pos = Fraction(0)
    for j in range(j1, N):  # segment [j h, (j+1) h]
        p, q = vals[j], vals[j + 1]
        if p >= 0 and q >= 0:
            pos += (p + q) / 2 * h
        elif p > 0 or q > 0:
            m = max(p, q)
            pos += h * m * m / (2 * (abs(p) + abs(q)))
    Ipos = 2 * pos  # both sides
    return F0, Ipos


def qa(r):
    return acb(r.numerator) / r.denominator


def P_acb(x, h, u):
    hh = qa(h)
    twopi = 2 * acb.pi()
    s = hh * qa(u[0])
    for j in range(1, len(u)):
        s += 2 * hh * qa(u[j]) * (twopi * j * hh * x).cos()
    return s


def to_q(x):
    """exact rational of an arb midpoint"""
    m, e = x.mid().man_exp()
    m, e = int(m), int(e)
    return Fraction(m * 2 ** e) if e >= 0 else Fraction(m, 2 ** (-e))


def cheb_to_power(c):
    """exact power-basis fmpq_poly of sum c_m T_m(s)"""
    T0, T1 = fmpq_poly([1]), fmpq_poly([0, 1])
    s2 = fmpq_poly([0, 2])
    out = fmpq_poly([0])
    Ts = [T0, T1]
    for m in range(2, len(c)):
        Ts.append(s2 * Ts[-1] - Ts[-2])
    for m, cm in enumerate(c):
        out += Ts[m] * fmpq(cm.numerator, cm.denominator)
    return out


def evalq(P, x):
    r = arb(0)
    for c in reversed(P.coeffs()):
        r = r * x + arb(c)
    return r


def abs_int_poly(p):
    """enclosure of int_{-1}^{1} |p(s)| ds for an exact rational polynomial p, or None if roots are ambiguous"""
    num = p.numer()
    if num.degree() < 1:
        return 2 * abs(arb(p[0]))
    if num.gcd(num.derivative()).degree() > 0:
        return None
    pts = [arb(-1)]
    for r, mult in num.complex_roots():
        if r.imag != 0:
            if r.imag.contains(0):
                return None      # could be real: ambiguous
            continue
        x = r.real
        if x.contains(-1) or x.contains(1):
            return None
        if x > -1 and x < 1:
            pts.append(x)
        elif not (x < -1 or x > 1):
            return None
    pts.append(arb(1))
    pts.sort(key=lambda t: float(t.mid()))
    for i in range(1, len(pts) - 1):   # roots must be separated
        if not (pts[i] < pts[i + 1]):
            return None
    P = p.integral()
    tot = arb(0)
    for i in range(len(pts) - 1):
        tot += abs(evalq(P, pts[i + 1]) - evalq(P, pts[i]))
    return tot


def cell_upper(fun, a, b, n, sigma, S, depth=0):
    """rigorous upper bound for int_a^b |fun| (a, b exact Fractions), fun band-limited to angular sigma, sup|fun| <= S"""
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
    M = (sigma ** (n + 1)) * S
    fact = arb(1)
    for k in range(2, n + 2):
        fact *= k
    eps = M * rada ** (n + 1) / (arb(2) ** n * fact)
    ip = abs_int_poly(cheb_to_power(cq))
    if ip is None:
        if depth > 6:
            raise RuntimeError(f"root ambiguity at [{a},{b}]")
        return (cell_upper(fun, a, mid, n, sigma, S, depth + 1) +
                cell_upper(fun, mid, b, n, sigma, S, depth + 1))
    return (rada * ip + 2 * rada * (eps + delta)).upper()


def l1_upper(h, u, K, plant_notail=False, w=Fraction(1), n=30):
    hh = qa(h)
    pi = acb.pi()
    N = len(u)
    S = h * abs(u[0]) + 2 * h * sum(abs(v) for v in u[1:])        # >= int |F^| >= sup |F|, >= sup |P|
    Sa = qa(S).real
    sigma = (2 * pi * qa(N * h)).real                                   # spectra inside [-N h, N h]

    def f(x):
        return ((pi * hh * x).sinc() ** 2 * P_acb(x, h, u)).real

    def g(y):
        return ((pi * hh * y).sin() ** 2 * P_acb(y, h, u)).real

    def integ(fun, B):
        tot = arb(0)
        k = 0
        while True:
            lo = k * w
            if lo >= B:
                break
            hi = min(lo + w, B)
            tot += cell_upper(fun, lo, hi, n, sigma, Sa)
            k += 1
        return tot

    X = Fraction(2 * K - 1, 2) / h
    I0 = integ(f, X)
    Q = 2 * integ(g, 1 / (2 * h))
    tail = arb(0) if plant_notail else Q / (pi.real ** 2 * (arb(2 * K - 3) / 2))
    tot = 2 * (I0 + tail)
    return tot, I0, Q


def main():
    path = sys.argv[1]
    claim = Fraction(sys.argv[2])
    K = int(sys.argv[3]) if len(sys.argv) > 3 else 20
    assert K >= 2
    plant = os.environ.get('CERT_PLANT_NOTAIL') == '1'
    A, h, u = load(path)
    F0, Ipos = exact_parts(A, h, u)
    num = F0 - A * Ipos
    L1, I0, Q = l1_upper(h, u, K, plant)
    L1_up = L1.upper()  # every piece above is already an upper bound
    numa = arb(num.numerator) / num.denominator
    J_low = (numa / L1_up).lower()
    ok = bool(num > 0 and J_low >= arb(claim.numerator) / claim.denominator)
    print(f"file={path} A={A} h={h} N={len(u)} K={K} plant_notail={plant}")
    print(f"F(0) = {F0} (= {float(F0):.12f})")
    print(f"int_(|t|>1) F^_+ = {Ipos} (= {float(Ipos):.12e})")
    print(f"||F||_1 enclosure = {L1.str(15, radius=True)}   (I0={I0.str(12)}, Q={Q.str(12)})")
    print(f"J(F) >= {J_low.str(12)}   1/J <= {(1 / J_low).upper().str(12)}")
    print(f"claim J >= {claim} ({float(claim)}): {'PASS' if ok else 'FAIL'}")
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()
