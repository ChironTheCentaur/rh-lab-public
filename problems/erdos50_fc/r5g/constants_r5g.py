"""R5g constants: every number quoted in R5G.md's lemmas, propositions and theorem is printed here (no typed digits
in the doc). Usage (from problems/erdos50_fc):
    python3 -I r5g/constants_r5g.py r5d/constants_r5d.out r5e/constants_r5e.out
theta and the T'-lo exponent 1.4 are read from R5d's output, the BHP exponent 0.525 from R5e's output. The exponent
inequalities of Theorem G are checked in exact rational arithmetic (fractions.Fraction); the script stops if one fails.
Needs mpmath."""
import sys, math
from fractions import Fraction as F
from mpmath import mp, mpf, e, exp, euler, log, ceil
mp.dps = 30

def read(fn):
    K = {}
    for ln in open(fn):
        if ln.startswith('#') or not ln.strip(): continue
        k, v = ln.split(None, 1); K[k] = v.strip()
    return K
K5d = read(sys.argv[1]); K5e = read(sys.argv[2])
TH = F(K5d['theta_prov']); LO = F(K5d['lo_exp']); BHP = F(K5e['bhp'])
EX = 2 - BHP                         # 1.475: BHP interval y^0.525 <=> window length x >= c R^(2 - 0.525)
def p(name, val, fmt='%.4f'):
    print('%-18s %s' % (name, val if isinstance(val, str) else fmt % val))
print('# R5g constants (mpmath dps=30 and exact rationals); theta, lo_exp from r5d/constants_r5d.out, bhp from r5e/constants_r5e.out')
p('theta', float(TH), '%.2f')
p('lo_exp', float(LO), '%.1f')
p('bhp', float(BHP), '%.3f')
p('bhp_ex', float(EX), '%.3f')
p('inv_lo', float(1 / LO), '%.4f')                    # X = H^(1/1.4)
p('beta_lo', float(1 / (LO * EX)), '%.4f')            # Prop V (iii)+(iv) need P' >= H^-(1/(1.4*1.475))
p('two_beta_lo', float(2 / (LO * EX)), '%.4f')        # per-cell version: P >= h^-beta and P^2 d <= eta force d <= eta h^(2 beta)
# Lemma B: (y - Lam, y] with 2 y^0.525 <= Lam <= y/2 holds >= (c_B / 2^0.525 / 2) Lam / log y >= (c_B/4) Lam/log y
two_b = mpf(2) ** mpf(float(BHP))
p('two_bhp', two_b, '%.3f')
p('lemB_den', 2 * two_b, '%.2f')                      # 2 * 2^0.525 = 2.88 <= 4
assert 2 * two_b <= 4
# Prop V Step 3: |g'| >= e^-a / a^2 with a <= 3R <= 1, block length >= (x_i/2) e^-1 / (9 R^2) >= x_i / (49 R^2)
c49 = 2 * e * 9
p('c49_exact', c49, '%.2f'); assert c49 <= 49
p('c49', 49, '%d')
# block needs Lam_i = x_i/(49 R^2) >= 2 y^0.525, y <= 2/R:  x_i >= 49 * 2 * 2^0.525 R^1.475
c142 = 49 * 2 * two_b
p('c142_exact', c142, '%.2f'); assert c142 <= 142
p('c142', 142, '%d')
p('c196', 4 * 49, '%d')                               # (c_B/4) * Lam_i / log y = c_B x_i / (196 R^2 log(2/R))
p('c392', 2 * 196, '%d')                              # times 1/(t x) >= (R/2)/x_i
p('c64', 64, '%d')                                    # Step 2: sum 1/s >= (c_B/64) R q / log(2q)
p('c25088', 64 * 392, '%d')
# ---------------- Theorem G exponents (exact) ----------------
kap = F(9, 10); pi1 = F(49, 100) * kap; pi2 = F(2, 5) * kap; zeta = kap - pi1 - pi2
def chk(name, cond):
    assert cond, name
    print('%-18s %s' % ('check_' + name, 'OK'))
chk('kappa_range', TH < kap < 1)                       # D_m inside [2h, h^theta] for large j
chk('pi_jump_lo', pi1 * EX > kap / LO)                 # (iv): X = H^(1/1.4) >> 142 R^1.475, R ~ 1/P ~ 2^(-pi1 j)
chk('pi_iii', pi1 < kap / LO)                          # (iii): X <= R/6
chk('pi_P2d', 2 * pi1 < kap)                           # P^2 d <= eta (P^2 d is exponentially small)
chk('pi2_ii', pi2 * EX > pi1)                          # (ii): R (q-1)^2 >= 4 (2q)^0.525 with q = P2 ~ 2^(pi2 j)
chk('pi2_i', pi2 < pi1)                                # (i): R <= 1/(12 q)
chk('zeta_pos', zeta > 0)                              # p0 ~ 2^(zeta j) is a prime below P2
chk('growth', pi2 > zeta)                              # mean E >= 2^((pi2 - zeta) j) / poly(j)
p('kappa', float(kap), '%.2f')
p('pi1', float(pi1), '%.3f')
p('pi2', float(pi2), '%.2f')
p('zeta', float(zeta), '%.3f')
p('growth', float(pi2 - zeta), '%.3f')
p('block_margin', float(pi1 * EX - kap / LO), '%.6f')
p('P2d_exp', float(2 * pi1 - kap), '%.3f')
p('pi1_lo', float(kap / (LO * EX)), '%.4f')
p('pi1_hi', float(min(kap / 2, kap / LO)), '%.2f')
# ---------------- multi-level heuristic ----------------
eg = exp(-euler)
p('egam', eg, '%.4f')
# own-domination heuristic: ratio_q = e^-gamma q / (L phi(m_<q) log^2 q (q u_{m>=q})^2); at q = 2, m_<q = 1, u_{m>=2} = u_m:
# the bottom level alone gives e^-gamma * 2 / (L log^2 2 (2 u_m)^2) -- O(1/L), d-free
p('bottom_q2_umax1', eg * 2 / (log(2) ** 2 * 4), '%.3f')   # at u_m = 1
