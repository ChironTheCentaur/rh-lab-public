# Numerical sanity check (NOT a proof) of CvS Thm 5.6 in the exact form formalized in ConnesCvS/Basic.lean.
import numpy as np
rng=np.random.default_rng(1)
tested=0; worst=0.0; skipped=0
for trial in range(4000):
    N=int(rng.integers(1,6)); idx=np.arange(-N,N+1)
    a_half=rng.normal(size=N+1); a=np.array([a_half[abs(i)] for i in idx])
    b_pos=rng.normal(size=N+1); b=np.array([0.0 if i==0 else np.sign(i)*b_pos[abs(i)] for i in idx])
    Q=np.array([[a[p] if p==q else (b[p]-b[q])/(idx[p]-idx[q]) for q in range(2*N+1)] for p in range(2*N+1)])
    w,V=np.linalg.eigh(Q)
    if w[1]-w[0]<1e-6: skipped+=1; continue
    xi=V[:,0]
    if np.linalg.norm(xi-xi[::-1])>1e-8: skipped+=1; continue   # ground state odd: hypothesis fails
    Q2=Q-w[0]*np.eye(2*N+1)  # shift keeps form (11): a_i -> a_i - w0
    # P(s) = sum_k xi_k prod_{j!=k}(j-s)
    P=np.poly1d([0.0])
    for k in range(2*N+1):
        t=np.poly1d([xi[k]])
        for j in range(2*N+1):
            if j!=k: t=t*np.poly1d([-1.0,float(idx[j])])
        P=P+t
    r=P.r
    m=max([abs(z.imag) for z in r]+[0.0]); worst=max(worst,m); tested+=1
print("tested",tested,"skipped(not simple-even)",skipped,"max |Im root| of P",worst)
# FT check: integral_0^1 e^{2pi i k x} e^{-i z x} dx vs (exp(i(2pi k - z))-1)/(i(2pi k - z))

# Control: same P(s) for a random EVEN vector (not a kernel vector) must sometimes have non-real roots.
bad=0;tot=0
for trial in range(500):
    N=int(rng.integers(1,6)); idx=np.arange(-N,N+1)
    h=rng.normal(size=N+1); xi=np.array([h[abs(i)] for i in idx])
    P=np.poly1d([0.0])
    for k in range(2*N+1):
        t=np.poly1d([xi[k]])
        for j in range(2*N+1):
            if j!=k: t=t*np.poly1d([-1.0,float(idx[j])])
        P=P+t
    tot+=1; bad+= max([abs(z.imag) for z in P.r]+[0.0])>1e-6
print("control random even vectors:",bad,"of",tot,"have a non-real root (must be > 0)")
