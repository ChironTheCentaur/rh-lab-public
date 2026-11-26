#!/usr/bin/env python3
"""Floating-point SANITY CHECK of the statement (not a certificate; the Lean proof is the result).
Evaluates Littlewood.lhs by mpmath quadrature for f(z) = (z - r1)^2 (z - r2) (z - r3) exp(z^2) on
[a, b] x [c, d] = [0, 2] x [-1, 3], with r1, r2 inside and r3 outside the rectangle, and compares it
with 2*pi*sum(mult * (Re rho - a)) over the zeros inside. Planted variants (weight b - Re rho, factor pi,
the outside zero counted) must DISAGREE, compared by name."""
import sys, mpmath as mp
mp.mp.dps = 30
a, b, c, d = 0, 2, -1, 3
zeros = {mp.mpc(0.5, 1.0): 2, mp.mpc(1.7, -0.3): 1, mp.mpc(2.6, 1.0): 1}   # last one outside
f = lambda z: mp.fprod([(z - r) ** m for r, m in zeros.items()]) * mp.exp(z * z)
ld = lambda z: mp.fsum([m / (z - r) for r, m in zeros.items()]) + 2 * z      # f'/f, exact
assert all(abs(mp.diff(f, z) / f(z) - ld(z)) < 1e-20 for z in [mp.mpc(0.3, 0.2), mp.mpc(1.1, 2.5)])
Q = lambda g, u, v: mp.quad(g, [u, (u + v) / 2, v])
lhs = (Q(lambda t: mp.log(abs(f(a + 1j * t))), c, d) - Q(lambda t: mp.log(abs(f(b + 1j * t))), c, d)
       + (b - a) * Q(lambda t: mp.re(ld(b + 1j * t)), c, d)
       - Q(lambda x: (x - a) * mp.im(ld(x + 1j * d)), a, b) + Q(lambda x: (x - a) * mp.im(ld(x + 1j * c)), a, b))
inside = {r: m for r, m in zeros.items() if a < r.real < b and c < r.imag < d}
rhs = {"true": 2 * mp.pi * mp.fsum([m * (r.real - a) for r, m in inside.items()]),
       "plant_weight_from_right": 2 * mp.pi * mp.fsum([m * (b - r.real) for r, m in inside.items()]),
       "plant_pi": mp.pi * mp.fsum([m * (r.real - a) for r, m in inside.items()]),
       "plant_outside_counted": 2 * mp.pi * mp.fsum([m * (r.real - a) for r, m in zeros.items()])}
agree = {k for k, v in rhs.items() if abs(lhs - v) < mp.mpf(10) ** -15}
print(f"lhs = {mp.nstr(lhs, 20)}")
for k, v in rhs.items():
    print(f"{k:24s} {mp.nstr(v, 20):>26s}  diff {mp.nstr(abs(lhs - v), 3)}")
ok = agree == {"true"}
print("NUMERIC SANITY:", "AGREES WITH THE STATEMENT, ALL 3 PLANTS DISAGREE" if ok else f"FAILED (agree={sorted(agree)})")
sys.exit(0 if ok else 1)
