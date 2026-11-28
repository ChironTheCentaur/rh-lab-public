#!/usr/bin/env python3
"""Numeric spot check for rung C3 (HardyC3, DiscFourier.lean).  Not a certificate: the Lean proof is.

Checks, at 50 digits (mpmath quadrature):
  (a) I(lam) := 2 * int_{-1}^{1} sqrt(1-y^2) cos(2 pi lam y) dy  equals  J1(2 pi lam)/lam   (lam != 0), and I(0) = pi;
  (b) the 2-D disc integral  int_{|x|<=rho} e(-x.xi) dx, computed directly in polar coordinates (no rotation step),
      equals rho^2 * I(rho*|xi|) for xi OFF the axes (so the rotation in the Lean proof is exercised);
  (c) |I(lam)| <= pi on a grid.
Planted controls (must be flagged): I with J1(2 pi lam)/(2 lam); the formula with rho instead of rho^2;
cos(pi lam y) instead of cos(2 pi lam y).  Exit 0 iff every true check passes AND every plant is caught
(set comparison of plant names).
"""
import sys
import mpmath as mp

mp.mp.dps = 50
TOL = mp.mpf(10) ** -30


def I(lam):
    f = lambda y: mp.sqrt(1 - y * y) * mp.cos(2 * mp.pi * lam * y)
    return 2 * mp.quad(f, [-1, 0, 1])


def I_bessel(lam):
    return mp.pi if lam == 0 else mp.besselj(1, 2 * mp.pi * lam) / lam


def disc_ft(rho, xi):
    # int_{|x|<=rho} exp(-2 pi i x.xi) dx in polar coordinates (r, t), x = r (cos t, sin t)
    a, b = xi
    g = lambda r, t: r * mp.exp(-2j * mp.pi * r * (a * mp.cos(t) + b * mp.sin(t)))
    return mp.quad(g, [0, rho], [0, mp.pi / 2, mp.pi, 3 * mp.pi / 2, 2 * mp.pi])


LAMS = [mp.mpf(0), mp.mpf('0.1'), mp.mpf('0.5'), mp.mpf(1), mp.mpf('2.75'), mp.mpf(-3), mp.mpf(7)]
CASES = [(mp.mpf('1.5'), (mp.mpf('0.3'), mp.mpf('-0.7'))), (mp.mpf('0.8'), (mp.mpf('1.1'), mp.mpf('0.4'))),
         (mp.mpf(2), (mp.mpf(0), mp.mpf(0)))]


def checks(Ifun, disc_rhs):
    bad = []
    for lam in LAMS:
        if abs(Ifun(lam) - I_bessel(lam)) > TOL:
            bad.append(('bessel', str(lam)))
        if abs(Ifun(lam)) > mp.pi + TOL:
            bad.append(('le_pi', str(lam)))
    for rho, xi in CASES:
        lhs = disc_ft(rho, xi)
        if abs(lhs - disc_rhs(Ifun, rho, xi)) > mp.mpf(10) ** -20:
            bad.append(('disc', str(rho)))
    return bad


true_rhs = lambda Ifun, rho, xi: rho ** 2 * Ifun(rho * mp.sqrt(xi[0] ** 2 + xi[1] ** 2))

ok = True
bad = checks(I, true_rhs)
print('true checks: failures =', bad)
ok &= (bad == [])

plants = {
    'half_bessel': (lambda lam: I(lam) / 2 if lam != 0 else mp.pi / 2, true_rhs),
    'rho_not_rho2': (I, lambda Ifun, rho, xi: rho * Ifun(rho * mp.sqrt(xi[0] ** 2 + xi[1] ** 2))),
    'pi_not_2pi': (lambda lam: 2 * mp.quad(lambda y: mp.sqrt(1 - y * y) * mp.cos(mp.pi * lam * y), [-1, 0, 1]),
                   true_rhs),
}
caught = set()
for name, (f, rhs) in plants.items():
    b = checks(f, rhs)
    print(f'plant {name}: failures = {len(b)}')
    if b:
        caught.add(name)
print('planted =', sorted(plants), 'caught =', sorted(caught))
ok &= (caught == set(plants))
print('PASS' if ok else 'FAIL')
sys.exit(0 if ok else 1)
