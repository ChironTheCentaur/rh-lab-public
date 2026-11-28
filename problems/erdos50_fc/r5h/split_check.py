"""R5h EVIDENCE: the two exact identities behind Lemma T''(b) / Lemma X, and the shape of the split, on a truncated law.
nu_y = law of sum_{y<q<=P} B_q a_q on a lattice of step 2^-LG restricted to [0, W) (exact restriction: all terms >= 0),
each a_q rounded to the lattice. Both identities are exact for the rounded walk (rounding is monotone in q), so they must
hold to float precision; they are what the proofs use, not the asymptotic estimates.
  I1 (first-hit decomposition): nu_Y(Wn) = sum_{p>Y} c_p nu_p(Wn - a_p),  c_p = (1/p) Pi(Y, p-),  for windows Wn not
     containing 0 (nu_p = law of the sum over q > p).
  I2 (coupling C): nu_{p1}(V) = Pi(p1, p2) nu_{p2}(V) for primes p1 < p2 and V inside [0, a_{p2}).
Shape (no pass/fail): f(X) = share of nu_Y([d, d+s]) from first hits p with d - a_p < X (Lemma X's near children),
next to nu_{p*}([0, X]) for the truncated law (what coupling + Fubini predict, times the near-constant S) and to the
untruncated asymptotic log(1/d)/log(1/X).
Usage: python3 -I r5h/split_check.py [--plant P1|P2|P3]
P1: c_p without Pi(Y, p-) (I1 must fail at every window).  P2: V runs 20 cells past a_{p2} (I2 must fail at every pair).
P3: nu_p recorded after adding p (law of the sum over q >= p; I1 must fail at every window)."""
import sys, math
import numpy as np
Y, P, LG, W = 30, 20000, 20, 0.02
plant = sys.argv[2] if len(sys.argv) > 2 and sys.argv[1] == '--plant' else None
sv = np.ones(P + 1, bool); sv[:2] = False
for i in range(2, int(P ** 0.5) + 1):
    if sv[i]: sv[i * i::i] = False
pr = [int(p) for p in np.flatnonzero(sv) if p > Y]
dl = 2.0 ** -LG; N = int(W / dl)
k = {p: int(round(-math.log1p(-1.0 / p) / dl)) for p in pr}
pre = {}; acc = 1.0
for p in pr: pre[p] = acc; acc *= 1 - 1.0 / p            # pre[p] = Pi(Y, p-)
PiYP = acc
WINS = [(d, sk) for d in (0.002, 0.004, 0.008) for sk in (16, 4)]     # window [d, d + d/sk]
cell = lambda x: int(round(x / dl))
win = {(d, sk): (cell(d), cell(d + d / sk)) for (d, sk) in WINS}   # [lo, hi) in cells
XS = (2, 4, 16, 64, 256)                                           # X = d / XS
PAIRS = [(307, 499), (499, 521), (997, 1999), (1999, 4001)]
keep = sorted({q for pq in PAIRS for q in pq} | set())
assert all(sv[q] for q in keep)
def mass(arr, lo, hi):
    lo = max(lo, 0); hi = min(hi, N)
    return float(arr[lo:hi].sum()) if hi > lo else 0.0
tot = {w: 0.0 for w in WINS}; near = {(w, x): 0.0 for w in WINS for x in XS}
store = {}; pstar = {}
A = np.zeros(N); A[0] = 1.0
for p in reversed(pr):                                           # A = law of sum over q > p
    if plant != 'P3': nup = A
    newA = A * (1 - 1.0 / p)
    if k[p] < N: newA[k[p]:] += A[:N - k[p]] / p
    if plant == 'P3': nup = newA
    c = (1.0 / p) * (1.0 if plant == 'P1' else pre[p])
    for w in WINS:
        lo, hi = win[w]
        if k[p] < hi:
            m = c * mass(nup, lo - k[p], hi - k[p]); tot[w] += m
            for x in XS:
                if lo - k[p] < cell(w[0] / x): near[(w, x)] += m
    if p in keep: store[p] = nup.copy()
    for w in WINS:                                               # p* = least prime with k_p <= lo (a_p <= d); shape rows only, not the proof's min Q
        if k[p] <= win[w][0]: pstar[w] = (p, nup.copy())
    A = newA
fail1 = set(); fail2 = set()
print('# R5h split check: nu over (%d, %d], lattice 2^-%d on [0, %g)%s' % (Y, P, LG, W, ', PLANT ' + plant if plant else ''))
print('# I1 first-hit decomposition, window [d, d + d/sk]: lhs nu_Y, rhs sum_p c_p nu_p, rel err')
for w in WINS:
    lo, hi = win[w]; L = mass(A, lo, hi); R = tot[w]; e = abs(L - R) / L
    if not e < 1e-9: fail1.add(w)
    print('%s d=%.3f sk=%2d %.10e %.10e %.1e' % ('ok  ' if e < 1e-9 else 'FAIL', w[0], w[1], L, R, e))
print('# I2 coupling, V = [0, a_p2) (cells): nu_p1(V), Pi(p1,p2) nu_p2(V), rel err')
for (p1, p2) in PAIRS:
    hiV = k[p2] + (20 if plant == 'P2' else 0)
    L = mass(store[p1], 0, hiV); pi12 = math.prod(1 - 1.0 / q for q in pr if p1 < q <= p2)
    R = pi12 * mass(store[p2], 0, hiV); e = abs(L - R) / L
    if not e < 1e-9: fail2.add((p1, p2))
    print('%s p1=%d p2=%d %.10e %.10e %.1e' % ('ok  ' if e < 1e-9 else 'FAIL', p1, p2, L, R, e))
print('# shape: f(X) = near-children share of nu_Y([d, d+d/sk]), nu_p*([0,X]) (truncated), log(1/d)/log(1/X) (untruncated asymptotic)')
for w in WINS:
    ps, arr = pstar[w]; row = []
    for x in XS:
        X = w[0] / x; f = near[(w, x)] / tot[w] if tot[w] > 0 else float('nan')
        row.append('X=d/%d %.3f %.3f %.3f' % (x, f, mass(arr, 0, cell(X)), math.log(1 / w[0]) / math.log(1 / X)))
    print('d=%.3f sk=%2d p*=%d | ' % (w[0], w[1], ps) + ' | '.join(row))
ALLW = set(WINS); ALLP = set(PAIRS)
if plant == 'P1' or plant == 'P3': ok = fail1 == ALLW; print('PLANT %s %s' % (plant, 'caught' if ok else 'MISSED'))
elif plant == 'P2': ok = fail2 == ALLP; print('PLANT %s %s' % (plant, 'caught' if ok else 'MISSED'))
else: ok = not fail1 and not fail2; print('SPLITCHECK PASS' if ok else 'SPLITCHECK FAIL')
sys.exit(0 if ok else 1)
