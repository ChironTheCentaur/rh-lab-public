"""Planted controls for cert_dual.py.  Usage: python3 -I controls_dual.py BEST.json CLAIM PRIMAL_LOWER
exit 0 iff every control gives its expected verdict."""
import json, os, subprocess, sys
from fractions import Fraction
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
best, claim, primal = sys.argv[1], Fraction(sys.argv[2]), Fraction(sys.argv[3])
rows = []


def run(path, cl, K=10):
    r = subprocess.run([sys.executable, '-I', os.path.join(HERE, 'cert_dual.py'), path, str(cl), str(K)],
                       capture_output=True, text=True)
    v = 'PASS' if r.returncode == 0 else ('REJECTED' if 'AssertionError' in r.stderr else 'FAIL')
    return v, r.stdout + r.stderr


def wr(name, d):
    p = os.path.join(HERE, 'ctl', name)
    os.makedirs(os.path.dirname(p), exist_ok=True)
    json.dump(d, open(p, 'w'))
    return p


def rec(name, plant, exp, got):
    rows.append((name, plant, exp, got, 'OK' if exp == got else 'WRONG'))


d = json.load(open(best))
A, h = Fraction(d['A']), Fraction(d['h'])
j1 = int(1 / h)

# D1 the certificate itself
rec('D1 best at claim', 'none', 'PASS', run(best, claim)[0])
# D2 overclaim by 1e-3
rec('D2 claim - 1e-3', 'claim below sup|G|', 'FAIL', run(best, claim - Fraction(1, 1000))[0])
# D3 constraint plants (checker must refuse the input)
for nm, j, val in [('G^ above 1 outside', j1 + 3, '11/10'), ('G^ below 1-A', j1 + 3, str(1 - A - Fraction(1, 100))),
                   ('G^ != 1 inside [-1,1]', j1 // 2, '99/100')]:
    e = dict(d); e['v'] = list(d['v']); e['v'][j] = val
    rec(f'D3 {nm}', f'v[{j}]={val}', 'REJECTED', run(wr(f'plant_{j}_{val.replace("/", "_")}.json', e), claim)[0])
# D4 trapezoid G^ (=1 on [-1,1], to 0 at 1+h): sup|G| = G(0) = int G^ = 2 + h exactly
trap = dict(A=d['A'], h=d['h'], v=['1'] * (j1 + 1))
p = wr('trapezoid.json', trap)
tv = 2 + h
rec('D4 trapezoid claim = 2+h - 1e-9', 'none (truth 2+h)', 'FAIL', run(p, tv - Fraction(1, 10**9))[0])
rec('D4 trapezoid claim = 2+h + 1e-9', 'none (truth 2+h)', 'PASS', run(p, tv + Fraction(1, 10**9))[0])
# D5 independent float max |G| on [0, 400] (step 1e-4) must not exceed the certified sup (red-team R3)
hh = float(h)
v = np.array([float(Fraction(t)) for t in d['v']])
mx = 0.0
for k in range(40):
    x = (np.arange(100_000) + 0.5) * 1e-4 + k * 10.0
    P = hh * v[0] + 2 * hh * sum(v[j] * np.cos(2 * np.pi * j * hh * x) for j in range(1, len(v)))
    mx = max(mx, float(np.max(np.abs(np.sinc(hh * x) ** 2 * P))))
import re
out = run(best, claim)[1]
mm = re.search(r"C\+\(\S+\) <= sup\|G\| <= \[([0-9.e+-]+) \+/- ([0-9.e+-]+)\]", out)
certsup = float(mm.group(1)) + float(mm.group(2))
rec('D5 float max|G| on [0,400], step 1e-4', 'none (independent sampling)', 'float<=certified sup',
    'float<=certified sup' if mx <= certsup else f'float={mx} cert={certsup}')
# D6 duality sanity: certified primal lower bound must not exceed the dual upper bound
rec('D6 primal lower <= dual claim', f'C+ >= {primal}', 'consistent', 'consistent' if primal <= claim else 'CONTRADICTION')

w = max(len(r[0]) for r in rows)
print(f"{'control':{w}}  plant | expected | got | verdict")
for r in rows:
    print(f"{r[0]:{w}}  {r[1]} | {r[2]} | {r[3]} | {r[4]}")
bad = [r for r in rows if r[4] != 'OK']
print(f"{len(rows) - len(bad)}/{len(rows)} controls as expected (float max|G| = {mx:.9f})")
sys.exit(1 if bad else 0)
