"""EVIDENCE for the KNOWN count #{m squarefree: phi(m) <= x} ~ x (residue 1, see R5D.md section 2).
Usage: python3 -I r5d/sqfree_count.py   (numpy; ~10 s). Sieves m <= 6x, which contains every m with phi(m) <= x for
x <= 10^6 (phi(m) > m/(e^gamma loglog m + 3/loglog m) for m >= 3, Rosser-Schoenfeld)."""
import numpy as np
X = 10 ** 6; N = 6 * X
phi = np.arange(N + 1); sq = np.ones(N + 1, bool)
for p in range(2, N + 1):
    if phi[p] == p:
        phi[p::p] -= phi[p::p] // p; sq[p * p::p * p] = False
m = np.arange(N + 1)
print('# x  #{m<=6x squarefree: phi(m)<=x}  ratio  largest such m')
for x in [10 ** 3, 10 ** 4, 10 ** 5, 10 ** 6]:
    sel = sq & (phi <= x) & (m >= 1)
    print(x, int(np.count_nonzero(sel)), '%.6f' % (np.count_nonzero(sel) / x), int(m[sel].max()))
