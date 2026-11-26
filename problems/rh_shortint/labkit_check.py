"""labkit numeric check for the rh_shortint certificates (rung 1 lower bounds, rung 3 upper bounds on CMS's C+(A)).

python3 -I labkit_check.py ITEM TIER   prints one LABKIT-NUM enclosure line, key "<item>:margin>0".
The margin is (certified bound) - (claim) for rung 1 and (claim) - (certified bound) for rung 3, as an Arb ball;
items with '@' are planted controls that must come out FAIL. Only tier "exact" is used (Arb at 160 bits, exact
rationals elsewhere); the precision ladder is not used because every decision is an interval enclosure.
"""
import json, os, sys
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'rung1'))
sys.path.insert(0, os.path.join(HERE, 'rung3'))
import cert as c1  # noqa: E402
import cert_dual as c3  # noqa: E402
from flint import arb, acb  # noqa: E402


def frac(q):
    return f"{q.numerator}/{q.denominator}" if q.denominator != 1 else str(q.numerator)


def ball(x):
    return c1.to_q(x) - c1.to_q(arb(x.rad())), c1.to_q(x) + c1.to_q(arb(x.rad()))


def j_low(A, h, u, K=20):
    F0, Ipos = c1.exact_parts(A, h, u)
    num = F0 - A * Ipos
    L1, _, _ = c1.l1_upper(h, u, K)
    return (arb(num.numerator) / num.denominator) / L1.upper()


def sup_G(A, h, v, K=10, w=Fr(1, 8), n=30):
    N = len(v)
    j1 = int(1 / h)
    if not ((1 / h).denominator == 1 and A >= 1 and all(v[j] == 1 for j in range(j1 + 1))
            and all(1 - A <= t <= 1 for t in v)):
        return None
    S = h * abs(v[0]) + 2 * h * sum(abs(t) for t in v[1:])
    Sa = c1.qa(S).real
    sigma = (2 * acb.pi() * c1.qa(N * h)).real
    hh, pi = c1.qa(h), acb.pi()

    def G(x):
        return ((pi * hh * x).sinc() ** 2 * c1.P_acb(x, h, v)).real

    X = Fr(2 * K - 1, 2) / h
    best, k = arb(0), 0
    while k * w < X:
        m = c3.cell_max(G, k * w, min((k + 1) * w, X), n, sigma, Sa)
        if c1.to_q(m) > c1.to_q(best):      # exact points (.upper()): exact comparison
            best = m
        k += 1
    tail = (Sa / (pi.real * (arb(2 * K - 1) / 2)) ** 2).upper()
    return best if c1.to_q(best) >= c1.to_q(tail) else tail


def load1(name):
    return c1.load(os.path.join(HERE, 'rung1', name))


def load3(name):
    d = json.load(open(os.path.join(HERE, 'rung3', name)))
    return Fr(d['A']), Fr(d['h']), [Fr(t) for t in d['v']]


TIGHT = {'r3t_a3611': ('gt9_a3611.json', Fr(12246, 10000)), 'r3t_a4': ('gt9_a4.json', Fr(12005, 10000))}   # rung 3 tightened (exchange LP, support 9)


def load3t(name):
    d = json.load(open(os.path.join(HERE, 'rung3', 'tight', name)))
    return Fr(d['A']), Fr(d['h']), [Fr(t) for t in d['v']]


def main():
    item, tier = sys.argv[1], sys.argv[2]
    assert tier == 'exact'
    base, _, plant = item.partition('@')
    if base in ('r1_a3611', 'r1_a4'):
        A, h, u = load1('f_a3611_h40.json' if base == 'r1_a3611' else 'f_a4_h40.json')
        claim = Fr(11987, 10000) if base == 'r1_a3611' else Fr(11745, 10000)
        if plant == 'negu1':
            u = list(u); u[1] = -u[1]                     # PLANTED: corrupted coefficient
        elif plant:
            raise SystemExit(f"unknown plant {plant}")
        m = j_low(A, h, u) - arb(claim.numerator) / claim.denominator
    elif base == 'r1_hat':                                # ||F||_1 = 1 exactly for a single hat
        h = Fr(1, 20)
        L1, _, _ = c1.l1_upper(h, [Fr(1)], 5, plant_notail=(plant == 'notail'))   # PLANTED: tail dropped
        m = arb(L1.upper()) - 1
    elif base in ('r3_a3611', 'r3_a4'):
        A, h, v = load3('gd_a3611.json' if base == 'r3_a3611' else 'gd_a4.json')
        claim = Fr(12477, 10000) if base == 'r3_a3611' else Fr(12277, 10000)
        if plant == 'over':
            claim -= Fr(1, 1000)                          # PLANTED: claim below the true sup
        elif plant == 'gtone':
            v = list(v); v[int(1 / h) + 3] = Fr(11, 10)   # PLANTED: G^ > 1 outside [-1,1]
        elif plant:
            raise SystemExit(f"unknown plant {plant}")
        s = sup_G(A, h, v)
        m = arb(-1) if s is None else arb(claim.numerator) / claim.denominator - s
    elif base in TIGHT:
        fname, claim = TIGHT[base]
        A, h, v = load3t(fname)
        if plant == 'over':
            claim -= Fr(1, 1000)                          # PLANTED: claim below the true sup
        elif plant:
            raise SystemExit(f"unknown plant {plant}")
        s = sup_G(A, h, v)
        m = arb(-1) if s is None else arb(claim.numerator) / claim.denominator - s
    elif base == 'r3_trap':                               # trapezoid G^: sup|G| = 2 + h exactly
        h = Fr(1, 40)
        v = [Fr(1)] * (int(1 / h) + 1)
        claim = 2 + h + (Fr(-1, 10**9) if plant == 'under' else Fr(1, 10**9))   # PLANTED (under): below truth
        m = arb(claim.numerator) / claim.denominator - sup_G(Fr(36, 11), h, v)
    else:
        raise SystemExit(f"unknown item {item}")
    lo, hi = ball(m)
    print("LABKIT-NUM " + json.dumps({"key": f"{item}:margin>0", "lo": frac(lo), "hi": frac(hi), "sense": ">",
                                      "bound": "0", "method": "interval", "prec": tier}))
    return 0


if __name__ == '__main__':
    sys.exit(main())
