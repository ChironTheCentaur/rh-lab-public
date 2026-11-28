"""Numeric spot check of PowerfulFC.ZetaPartial (BG0), with planted wrong constants.

For sigma in {2/3, 3/2} and z in a grid, evaluates
  R = sum_{1<=n<=z} n^-sigma - (zeta(sigma) + z^(1-sigma)/(1-sigma) - ({z}-1/2) z^-sigma)
with mpmath at 40 digits and checks |R| <= (2 sigma/3) z^(-sigma-1) (the Lean bound abs_sum_sub_le).
Plants: zeta(sigma) shifted by 1e-3, the coefficient 1/(1-sigma) replaced by 1/(1-sigma)+1e-3, and the
psi term dropped must each violate the bound at some grid point. Floats are not a proof; the proof is the Lean.
"""
import sys
import mpmath as mp

mp.mp.dps = 40
GRID = [mp.mpf(z) / 4 for z in range(4, 4 * 400)] + [mp.mpf(10) ** k + mp.mpf('0.37') for k in range(3, 6)]


def worst(sigma, zeta_val, coef, psi_on):
    out = mp.mpf(0)
    for z in GRID:
        N = int(mp.floor(z))
        s = mp.fsum(mp.mpf(n) ** (-sigma) for n in range(1, N + 1))
        psi = (z - N - mp.mpf(1) / 2) if psi_on else 0
        R = s - (zeta_val + z ** (1 - sigma) * coef - psi * z ** (-sigma))
        out = max(out, abs(R) / (2 * sigma / 3 * z ** (-sigma - 1)))
    return out


def main():
    ok = True
    for sigma in (mp.mpf(2) / 3, mp.mpf(3) / 2):
        zv, c = mp.zeta(sigma), 1 / (1 - sigma)
        w = worst(sigma, zv, c, True)
        print(f"sigma={mp.nstr(sigma, 6)} zeta={mp.nstr(zv, 15)} true: max |R|/bound = {mp.nstr(w, 6)}")
        ok &= w <= 1
        for name, args in [("zeta+1e-3", (zv + mp.mpf('1e-3'), c, True)),
                           ("coef+1e-3", (zv, c + mp.mpf('1e-3'), True)),
                           ("no psi term", (zv, c, False))]:
            wp = worst(sigma, *args)
            caught = wp > 1
            print(f"  plant {name}: max ratio {mp.nstr(wp, 6)} -> {'CAUGHT' if caught else 'MISSED'}")
            ok &= caught
    print("PASS" if ok else "FAIL")
    sys.exit(0 if ok else 1)


main()
