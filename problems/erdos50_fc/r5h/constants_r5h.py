"""R5h constants: every number quoted in R5H.md is printed here (no typed digits in the doc).
Usage (from problems/erdos50_fc):
    python3 -I r5h/constants_r5h.py r5d/constants_r5d.out
Reads from R5d's output: the T'-lo exponent 1.4 (lo_exp), C_up, the (ii)-part coefficient 12.5506 (eps_ii_coef),
e^-gamma, and the printed Huxley exponent (checked against the exact 7/12 of Huxley's theorem).
Exponent inequalities are checked in exact rationals (fractions.Fraction); the script stops if one fails. Needs mpmath."""
import sys
from fractions import Fraction as F
from mpmath import mp, mpf, euler, exp, log
mp.dps = 30

def read(fn):
    K = {}
    for ln in open(fn):
        if ln.startswith('#') or not ln.strip(): continue
        k, v = ln.split(None, 1); K[k] = v.strip()
    return K
D = read(sys.argv[1])
def p(name, val, fmt='%.4f'):
    print('%-18s %s' % (name, val if isinstance(val, str) else fmt % val))

LO = F(D['lo_exp'])                     # 1.4, the band exponent (T'' is used with kappa = LO for the band)
HUX = F(7, 12)                          # Huxley (1972): primes in [t - t^(7/12+eps), t], asymptotically (KNOWN, R5D section 1)
assert abs(float(HUX) - float(D['huxley'])) < 5e-5, 'R5d printed Huxley exponent disagrees with 7/12'
KAP_MAX = 2 - HUX                       # 17/12: T'' and Lemma X hold for every window exponent kappa < 17/12
KAP2 = F(141, 100)                      # (parameter) 1.41, the exponent used at an exit (one level after leaving the band)
CUP = int(D['C_up']); EPS2 = mpf(D['eps_ii_coef'])
print('# R5h constants (mpmath dps=30 and exact rationals); lo_exp, C_up, eps_ii_coef, huxley from r5d/constants_r5d.out')
p('lo_exp', float(LO), '%.1f')
p('kappa2', float(KAP2), '%.2f')
p('huxley', float(HUX), '%.4f')
p('kappa_max', float(KAP_MAX), '%.4f')
p('huxley_frac', '%d/%d' % (HUX.numerator, HUX.denominator))
p('kappa_max_frac', '%d/%d' % (KAP_MAX.numerator, KAP_MAX.denominator))
# exponent checks used in Lemma T'' / Lemma X / Corollary X
assert LO < KAP2 < KAP_MAX <= F(3, 2); p('check_kappa_order', 'OK')        # 1.4 < 1.41 < 17/12 <= 3/2 (T'-up needs s >= d^(3/2))
# Corollary X: after an exit, x <= (2s)^(1/1.4) so x^1.41 <= (2s)^(1.41/1.4) <= s for small s: needs 1.41/1.4 > 1
assert KAP2 / LO > 1; p('kap2_over_lo', float(KAP2 / LO), '%.5f'); p('check_exit_window', 'OK')
b = 1 / LO
p('tax', float(b), '%.4f')                                                 # exit tax lower bound 1/1.4
p('band_far_share', float(1 - b), '%.4f')                                  # heuristic: far share of an absorbed chain
p('life', float(LO - 1), '%.1f')                                           # band atoms exit within (1.4 - 1) j0 levels
p('budget', float(b / (LO - 1)), '%.3f')                                   # Proposition P: eta_* >= (budget - o(1))/(A j0)
p('budget3', float(3 * b / (LO - 1)), '%.2f')                              # same in eta 2^-M units (eta_* = eta 2^-M / 3)
bH = 1 / KAP_MAX
p('hux_horizon', float(bH), '%.4f')                                        # 12/17
p('hux_horizon_frac', '%d/%d' % (bH.numerator, bH.denominator))
p('far_share_H', float(1 - bH), '%.4f')                                    # 5/17
p('far_share_H_frac', '%d/%d' % ((1 - bH).numerator, (1 - bH).denominator))
p('near_sparse', float(F(1, 2)), '%.4f')                                   # chain jumps over [j/2, j]
p('near_gap', float(bH - F(1, 2)), '%.4f')                                 # 12/17 - 1/2
# Lemma T'' middle piece: 135 * 128 ; tail piece: 135 * 12.5506 (R5d's (ii)-part coefficient)
p('C_up', CUP, '%d')
p('mid_const', CUP * 128, '%d')
p('tail_const', CUP * EPS2, '%.1f')
p('eps_ii_coef', EPS2, '%.4f')
# coupling sum: sum of 1/q over the Q-range <= 21 X/(d log(1/d)): 2 * 3 * 2 / 0.59 rounded up (MV count 2Y/logY, 1/q <= 2d,
# Y <= 3X/d^2, log Y >= (2 - kappa) log(1/d) >= 0.583 log(1/d))
cq = mpf(12) / float(2 - KAP2)                # 12 / (2 - 1.41)
p('couple_exact', cq, '%.2f'); assert cq <= 21; p('couple', 21, '%d')
cqmax = F(12) / (2 - KAP_MAX)              # 12 / (7/12): the same constant for every kappa < 17/12 (headline, Sec. 2 remark)
assert cqmax <= 21; p('couple_max', float(cqmax), '%.2f')
# own-spike count in the band [j^3 h, s^(1/1.4)] (R5d Prop. Lambda with theta -> 1/1.4), M = o(j)
eg = exp(-euler)
cband = eg * (LO - 1) / (2 * log(2))
p('egam', eg, '%.4f')
p('c_band', cband, '%.4f')
