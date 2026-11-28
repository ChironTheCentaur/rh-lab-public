"""R5f constants: every number quoted in R5F.md's lemmas and propositions is printed here (no typed digits in the doc).
Usage (from problems/erdos50_fc): python3 -I r5f/constants_r5f.py r5d/constants_r5d.out r5e/constants_r5e.out
theta is read from R5d's output; c_top and own_frac are recomputed and asserted equal to R5e's printed values. Needs mpmath."""
import sys
from mpmath import mp, mpf, log, euler, exp, sqrt, findroot
mp.dps = 30

def read(fn):
    K = {}
    for ln in open(fn):
        if ln.startswith('#') or not ln.strip(): continue
        k, v = ln.split(None, 1); K[k] = v.strip()
    return K
K5d = read(sys.argv[1]); K5e = read(sys.argv[2])
th = mpf(K5d['theta_prov'])
# recomputed from their definitions (R5E.md Prop Sigma(a), Cor Sigma(c)), NOT from R5e's 4-digit renderings; the
# assertions below check that they reproduce R5e's printed values to the digits R5e printed
ctop = 1 / ((1 / th - 1) * log(2)); own = 1 - log(2)
assert '%.4f' % ctop == K5e['c_top'] and '%.4f' % own == K5e['own_frac']
assert '%.2f' % (34 * ctop) == K5e['c_top34'] and '%.1f' % (34 * ctop / own) == K5e['c_top34_own']
def p(name, val, fmt='%.4f'):
    print('%-16s %s' % (name, fmt % val if not isinstance(val, str) else val))
print('# R5f constants (mpmath, dps=30); theta from r5d/constants_r5d.out; c_top, own_frac recomputed, equal to r5e/constants_r5e.out')
p('theta', th, '%.2f')
eg = exp(-euler)
# Lemma R: beta_j = e^-gamma/(L theta^2 j^2 log^2 2); beta_j < 1/2 iff j > j_R(L) = sqrt(2 e^-gamma/(L theta^2)) / log 2
p('beta_coef', eg / (th ** 2 * log(2) ** 2), '%.4f')          # beta_j j^2 L
jR = sqrt(2 * eg / th ** 2) / log(2)
p('jR_L1', jR, '%.3f')                                          # threshold at L = 1
p('jR_L1_int', int(jR) + 1, '%d')                               # first integer level with beta_j < 1/2 at L = 1
# Proposition R: per-m factor 4(1 + 2.5 kappa); kappa = 3 on the P^2 d_J <= 1 pairs -> 34 (R5e's c_top34 = 34 c_top)
p('propR_k3', 4 * (1 + mpf(5) / 2 * 3), '%d')
p('c_top', ctop, '%.4f')
p('c_top34', 34 * ctop, '%.2f')
p('c_top34_own', 34 * ctop / own, '%.1f')
p('loglog2', log(log(2)), '%.4f')                               # log log X_0 = log j + log log 2 + o(1)
# where the Proposition R bound (normalised by the own-dominated pairs) first drops below 1/2: an asymptotic bound only
f = lambda j: 34 * ctop / own * (log(j) + log(log(2))) / j - mpf(1) / 2
p('j_half', findroot(f, 8000), '%.0f')
p('propR_j32', 34 * ctop / own * (log(32) + log(log(2))) / 32, '%.1f')   # value at j = 32: large, finite j says nothing
# Proposition U: count <= 2^(M+1) E / ((1 - 4/K) tau); at K = 8 the factor is 2^(M+2)/tau
p('U_K8', 2 / (1 - mpf(4) / 8), '%d')
# Corollary U2: BG_c needs E < 1/4 - o(1) (own_m(J) >= (1/4 - o(1)) L h); the script uses E <= 1/5, Markov factor 5
p('E_cut', mpf(1) / 5, '%.2f')
p('markov', 5, '%d')
