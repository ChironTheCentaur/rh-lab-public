"""R5d constants: every number quoted in R5D.md's proofs and counts is printed here (no typed digits in the doc).
Usage (from problems/erdos50_fc): python3 -I r5d/constants_r5d.py ../lean_classics/LeanClassics/ThetaCorS.lean
The Rosser-Schoenfeld constant 1.25506 (pi(x) < 1.25506 x/log x, x > 1) is cut from the Lean statement of
ThetaCorS.primeCounting_lt_S, not typed. Needs mpmath."""
import re, sys
from mpmath import mp, mpf, euler, exp, log, ceil, zeta
mp.dps = 30
src = open(sys.argv[1]).read()
i = src.index('theorem primeCounting_lt_S'); m = re.search(r'< ([0-9.]+) \* \(x / log x\)', src[i:i + 400])
RS_txt = m.group(1); RS = mpf(RS_txt)
egam = exp(-euler)
L0 = mpf(26)                      # log(1/d0), d0 = e^-26
def p(name, val, fmt='%.4f'):
    print('%-14s %s' % (name, fmt % val if not isinstance(val, str) else val))
print('# R5d constants (mpmath, dps=30); log(1/d0) =', int(L0))
p('RS', RS_txt, '%s')
p('egam', egam, '%.12f')
p('twoRS', 2 * RS, '%.5f')
r = 1 / (1 - 2 / (L0 - log(2)))  # 1/Pi(x,2x) bound at x = 1/(2 d0), Montgomery-Vaughan
p('r_pi', r, '%.4f')
Ai = 32 * r * (2 + exp(-L0))      # term (i): 2d * r * 16 h/(d^2 log) * (2 + d) for y >= 1/d
p('A_i', Ai, '%.2f')
eps = 10 * RS / L0                # term (ii) factor at d = d0
p('eps_ii_coef', 10 * RS, '%.4f')
p('eps_ii', eps, '%.4f')
C = Ai / (1 - eps)
p('C_up_exact', C, '%.2f')
p('C_up', ceil(C), '%d')
th = mpf('0.72')                  # provable upper end of the smooth range: d <= h^0.72
p('theta_prov', th, '%.2f')
p('cLam_prov', egam * (1 / th - 1) / (2 * log(2)), '%.4f')
p('cLam_heur', egam * (2 - 1) / (2 * log(2)), '%.4f')
cK = 3 * egam / log(2)
p('cK_sqf', cK, '%.4f')
p('cK_R5c2', 3 * zeta(2) * zeta(3) / zeta(6) * egam / log(2), '%.4f')   # R5c2's all-m constant 3 c_L e^-gamma, divided by log 2
p('ratio_prov', cK / (egam * (1 / th - 1) / (2 * log(2))), '%.2f')
p('ratio_heur', cK / (egam / (2 * log(2))), '%.2f')
p('need_prov', 2 * cK / (egam * (1 / th - 1) / (2 * log(2))), '%.1f')
p('need_factor', 2 * cK / (egam / (2 * log(2))), '%.1f')
p('bands_coef', log(2) / (6 * egam), '%.4f')
p('dickman2', 1 - log(2), '%.4f')
p('huxley', mpf(7) / 12, '%.4f')
p('lo_exp', mpf('1.4'), '%.1f')
