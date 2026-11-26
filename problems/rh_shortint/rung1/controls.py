"""Planted controls for cert.py. Each control states what it plants and what verdict is expected.
Run: python3 -I controls.py   (exit 0 iff every control gives its expected verdict)."""
import json, os, subprocess, sys
from fractions import Fraction
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import cert  # noqa: E402

rows = []


def run(path, claim, K=20, env=None):
    e = dict(os.environ)
    e.update(env or {})
    r = subprocess.run([sys.executable, '-I', os.path.join(HERE, 'cert.py'), path, str(claim), str(K)],
                       capture_output=True, text=True, env=e)
    return r.returncode, r.stdout


def record(name, plant, expected, got):
    ok = expected == got
    rows.append((name, plant, expected, got, 'OK' if ok else 'WRONG'))


def wr(name, d):
    p = os.path.join(HERE, 'ctl', name)
    os.makedirs(os.path.dirname(p), exist_ok=True)
    json.dump(d, open(p, 'w'))
    return p


# C1: single hat, ||F||_1 = 1 exactly (F = h sinc^2(pi h x), int = 1). Upper bound must be >= 1.
hat = dict(A='4', h='1/20', u=['1'])
A, h, u = Fraction(4), Fraction(1, 20), [Fraction(1)]
L1, I0, Q = cert.l1_upper(h, u, 5)
record('C1 hat L1 encloses truth', 'none (truth = 1)', 'bound>=1', 'bound>=1' if L1.upper() >= 1 else 'bound<1')
# C2: same, tail term dropped (planted defect). Bound must fall below the truth, proving the tail term is live.
L1p, _, _ = cert.l1_upper(h, u, 5, plant_notail=True)
record('C2 hat, tail dropped', 'CERT_PLANT_NOTAIL', 'bound<1', 'bound>=1' if L1p.upper() >= 1 else 'bound<1')

for fname, claim in [('f_a3611_h40.json', Fraction(11987, 10000)), ('f_a4_h40.json', Fraction(11745, 10000))]:
    path = os.path.join(HERE, fname)
    code, out = run(path, claim)
    record(f'C3 {fname} at claim {claim}', 'none', 'PASS', 'PASS' if code == 0 else 'FAIL')
    # C4: overclaim by 1e-3 (above the float LP optimum for this function)
    code, out = run(path, claim + Fraction(1, 1000))
    record(f'C4 {fname} overclaim +1e-3', 'claim above J(F)', 'FAIL', 'PASS' if code == 0 else 'FAIL')
    # C6: perturbed F (u_1 sign flipped) must fail the same claim
    d = json.load(open(path))
    d['u'][1] = str(-Fraction(d['u'][1]))
    p = wr('perturbed_' + fname, d)
    code, out = run(p, claim)
    record(f'C6 {fname} u_1 negated', 'corrupted coefficient', 'FAIL', 'PASS' if code == 0 else 'FAIL')
    # C7: independent float ||F||_1 (numpy, [0, 4000], 4e7 midpoints) must sit below the certified bound
    hh = float(Fraction(d['h']))
    d0 = json.load(open(path))
    uu = np.array([float(Fraction(v)) for v in d0['u']])
    X, n, tot = 4000.0, 40_000_000, 0.0
    for k in range(40):
        x = (np.arange(n // 40) + 0.5) * (X / n) + k * X / 40
        P = hh * uu[0] + 2 * hh * sum(uu[j] * np.cos(2 * np.pi * j * hh * x) for j in range(1, len(uu)))
        tot += np.sum(np.abs(np.sinc(hh * x) ** 2 * P)) * (X / n)
    L1c, _, _ = cert.l1_upper(Fraction(d0['h']), [Fraction(v) for v in d0['u']], 20)
    fl = 2 * tot
    got = 'float<=cert, gap<1e-4' if (fl <= float(L1c.upper()) and float(L1c.upper()) - fl < 1e-4) else f'float={fl} cert={L1c.upper()}'
    record(f'C7 {fname} float L1 vs cert', 'none (independent quadrature)', 'float<=cert, gap<1e-4', got)
    # C8: independent float of int_{|t|>1} F^_+ (fine grid) vs exact
    A_, h_, u_ = cert.load(path)
    F0, Ipos = cert.exact_parts(A_, h_, u_)
    t = np.linspace(1, len(uu) * hh, 2_000_001)
    knots = np.arange(len(uu) + 1) * hh
    vals = np.append(uu, 0.0)
    Fh = np.interp(t, knots, vals)
    ipf = 2 * np.trapezoid(np.maximum(Fh, 0), t)
    record(f'C8 {fname} positive part', 'none (independent quadrature)', 'agree<1e-9',
           'agree<1e-9' if abs(ipf - float(Ipos)) < 1e-9 else f'float={ipf} exact={float(Ipos)}')

# C9: positive-part formula on a hand case with a sign change: h=1/2, u=[0,0,1,-1] -> F^ on [1,3/2] goes 1 -> -1,
# [3/2,2] goes -1 -> 0. Positive area one side = 1/8, both sides 1/4.
_, Ip = cert.exact_parts(Fraction(4), Fraction(1, 2), [Fraction(0), Fraction(0), Fraction(1), Fraction(-1)])
record('C9 hand positive part', 'none (truth 1/4)', '1/4', str(Ip))

w = max(len(r[0]) for r in rows)
print(f"{'control':{w}}  plant | expected | got | verdict")
for r in rows:
    print(f"{r[0]:{w}}  {r[1]} | {r[2]} | {r[3]} | {r[4]}")
bad = [r for r in rows if r[4] != 'OK']
print(f"{len(rows) - len(bad)}/{len(rows)} controls as expected")
sys.exit(1 if bad else 0)
