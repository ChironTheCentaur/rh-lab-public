#!/usr/bin/env python3
"""Numeric spot check for rung C4 (HardyC4, DiscAsymp.lean).  Not a certificate: the Lean proof is.

At 30 digits (mpmath; I(t) = J1(2 pi t)/t, itself checked against the defining integral in disc_ft_check.py and
re-checked here at three points):
  (a) the main term  M(t) = pi^-1 t^(-3/2) cos(2 pi t - 3 pi/4)  leaves  |I(t) - M(t)| * t^(5/2) <= 0.2  for t on a
      grid in [1, 2000] (the Lean constant is larger; this only fixes the main term's constant and phase);
  (b) the contour identity used in the Lean proof (rectangle [-1,1] x [-1,0], principal branches):
      int_{-1}^{1} sqrt(1-y^2) e(-ty) dy = B(t) + i int_0^1 f(1-is) ds - i int_0^1 f(-1-is) ds,
      f(z) = (1-z)^(1/2) (1+z)^(1/2) exp(-2 pi i t z),  B(t) = int_{-1}^{1} f(x - i) dx.
Planted controls (must be flagged, set comparison): phase -pi/4 instead of -3pi/4; constant 1/(2 pi) instead of 1/pi;
exponent t^(-1/2) instead of t^(-3/2); and a contour identity with the two vertical sides' signs swapped.
"""
import sys
import mpmath as mp

mp.mp.dps = 30

def I(t):
    return mp.besselj(1, 2 * mp.pi * t) / t

def I_int(t):
    return 2 * mp.quad(lambda y: mp.sqrt(1 - y * y) * mp.cos(2 * mp.pi * t * y), mp.linspace(-1, 1, 41))

def main_true(t):  return mp.cos(2*mp.pi*t - 3*mp.pi/4) / (mp.pi * t**mp.mpf(1.5))
def main_phase(t): return mp.cos(2*mp.pi*t - mp.pi/4) / (mp.pi * t**mp.mpf(1.5))
def main_const(t): return mp.cos(2*mp.pi*t - 3*mp.pi/4) / (2*mp.pi * t**mp.mpf(1.5))
def main_exp(t):   return mp.cos(2*mp.pi*t - 3*mp.pi/4) / (mp.pi * t**mp.mpf(0.5))

GRID = [mp.mpf(1) + mp.mpf(k) / 7 for k in range(0, 140)] + [mp.mpf(x) for x in (50.3, 123.45, 500.1, 999.9, 2000.37)]
BOUND = mp.mpf('0.2')

def check_main(M):
    return [str(t) for t in GRID if abs(I(t) - M(t)) * t ** mp.mpf(2.5) > BOUND]

def f(t, z):
    return mp.sqrt(1 - z) * mp.sqrt(1 + z) * mp.exp(-2j * mp.pi * t * z)

def contour_rhs(t, sign):
    B = mp.quad(lambda x: f(t, x - 1j), [-1, 0, 1])
    R = mp.quad(lambda s: f(t, 1 - 1j * s), [0, 1])
    L = mp.quad(lambda s: f(t, -1 - 1j * s), [0, 1])
    return B + sign * (1j * R - 1j * L)

def check_contour(sign):
    bad = []
    for t in (mp.mpf(1), mp.mpf('2.3'), mp.mpf(5)):
        lhs = mp.quad(lambda y: mp.sqrt(1 - y * y) * mp.exp(-2j * mp.pi * t * y), mp.linspace(-1, 1, 21))
        if abs(lhs - contour_rhs(t, sign)) > mp.mpf(10) ** -15:
            bad.append(str(t))
        if abs(2 * lhs.real - I(t)) > mp.mpf(10) ** -15 or abs(I_int(t) - I(t)) > mp.mpf(10) ** -15:
            bad.append('I' + str(t))
    return bad

ok = True
b = check_main(main_true); print('true main term: failures =', b); ok &= (b == [])
worst = max(abs(I(t) - main_true(t)) * t ** mp.mpf(2.5) for t in GRID)
print('max |I - M| t^(5/2) on grid =', mp.nstr(worst, 6))
b = check_contour(1); print('true contour identity: failures =', b); ok &= (b == [])
plants = {'phase_pi4': lambda: check_main(main_phase), 'const_2pi': lambda: check_main(main_const),
          'exp_half': lambda: check_main(main_exp), 'contour_swap': lambda: check_contour(-1)}
caught = set()
for name, fn in plants.items():
    r = fn(); print(f'plant {name}: failures = {len(r)}')
    if r: caught.add(name)
print('planted =', sorted(plants), 'caught =', sorted(caught))
ok &= (caught == set(plants))
print('PASS' if ok else 'FAIL')
sys.exit(0 if ok else 1)
