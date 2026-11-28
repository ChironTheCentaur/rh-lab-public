"""R5e constants: every number quoted in R5E.md's propositions is printed here (no typed digits in the doc).
Usage (from problems/erdos50_fc): python3 -I r5e/constants_r5e.py r5d/constants_r5d.out
theta = 0.72 and c_Lambda are read from R5d's machine output (not retyped). Needs mpmath."""
import sys
from mpmath import mp, mpf, log, quad, euler, exp
mp.dps = 30
K5d = {}
for ln in open(sys.argv[1]):
    if ln.startswith('#') or not ln.strip(): continue
    k, v = ln.split(None, 1); K5d[k] = v.strip()
th = mpf(K5d['theta_prov']); cLam = mpf(K5d['cLam_prov'])
def p(name, val, fmt='%.4f'):
    print('%-16s %s' % (name, fmt % val if not isinstance(val, str) else val))
print('# R5e constants (mpmath, dps=30); theta, cLam read from r5d/constants_r5d.out')
p('theta', th, '%.2f')
p('cLam', cLam, '%.4f')
# Prop Sigma(a): #{m: D_m nonempty}/C_j <= (1+o(1)) c_top / j, c_top = 1/((1/theta - 1) log 2)
ctop = 1 / ((1 / th - 1) * log(2))
p('c_top', ctop, '%.4f')
p('c_top14', 14 * ctop, '%.2f')            # K = 1: (4 + 10K) c_top
# Prop Sigma(b): BHP exponent 0.525 -> P >= (c1/h)^(1/1.475); window coefficient (1/2)(3/5)^2 = 9/50
bhp = mpf('0.525'); p('bhp', bhp, '%.3f')
p('bhp_inv', 1 / (2 - bhp), '%.4f')         # exponent 1/1.475 of 1/h
p('win_coef', mpf(9) / 50, '%.2f')
p('c1', 50 / mpf(9), '%.2f')
p('dens_fac', 2 * th ** 2 * log(2), '%.4f')  # D(J) >= (2 theta^2 log 2 - o(1)) j L
# fractions of Lambda (weight t^-2 on [theta, 1], t = log(1/d)/log(1/h)) with P(m) > x^(1/(c t)): integrand log(c t)^+
def frac_th(c, th0):
    lo = max(th0, 1 / c)
    num = quad(lambda t: log(c * t) / t ** 2, [lo, 1]) if lo < 1 else mpf(0)
    return num / (1 / th0 - 1)
p('c_bhp', frac_th(2 - bhp, th), '%.4f')                    # proved dense fraction (theta = 0.72)
p('c_hux', frac_th(mpf(11) / 6, th), '%.4f')                # Huxley almost-all exponent 1/6 (sketch)
p('c_half', frac_th(mpf(2), th), '%.4f')                    # resolution threshold h^(-1/2) (heuristic), theta = 0.72
p('c_half_heur', frac_th(mpf(2), mpf(1) / 2), '%.4f')       # same on the heuristic range theta = 1/2
p('c_half_closed', ((log(2 * th) + 1) / th - (log(2) + 1)) / (1 / th - 1), '%.4f')  # closed form cross-check
p('anc_frac', log(2), '%.4f')                               # ancestor-dominated fraction (P > d^-1/2), heuristic
p('own_frac', 1 - log(2), '%.4f')
p('alpha_lo', 1 / (2 - bhp), '%.4f')                        # Dickman lemma alpha range for c_bhp: [1/1.475, 1/(1.475 theta)]
p('alpha_hi', 1 / ((2 - bhp) * th), '%.4f')
p('c_top34', 34 * ctop, '%.2f')                             # K = 3: (4 + 10K) c_top
p('grey', log(2) - frac_th(2 - bhp, th), '%.4f')            # Lambda-fraction with P^2 d > 1 but P < P_BHP (open)
p('anc_minus_half', log(2) - frac_th(mpf(2), th), '%.4f')   # heuristic: ancestor-dominated but comb not resolved in J
p('half_minus_bhp', frac_th(mpf(2), th) - frac_th(2 - bhp, th), '%.4f')
p('c_top34_own', 34 * ctop / (1 - log(2)), '%.1f')         # Sigma(a) normalised by the own-dominated pairs
p('inv_log_x', 1 / log(mpf(2) ** 21), '%.3f')               # share of primes among m with phi(m) ~ 2^21
