import numpy as np
rng=np.random.default_rng(1)
worst=0;cnt=0
for trial in range(3000):
    N=rng.integers(1,6); idx=np.arange(-N,N+1); n=len(idx)
    a=rng.normal(size=n)*3; b=rng.normal(size=n)*3
    Q=np.array([[a[p] if p==q else (b[p]-b[q])/(idx[p]-idx[q]) for q in range(n)] for p in range(n)])
    w,V=np.linalg.eigh(Q); Q=Q-w[0]*np.eye(n); xi=V[:,0]
    # P(s)=sum xi_k prod_{j!=k}(j-s)
    P=np.poly1d([0.0])
    for k in range(n):
        t=np.poly1d([xi[k]])
        for j in range(n):
            if j!=k: t=t*np.poly1d([-1.0,idx[j]])
        P=P+t
    r=P.r
    m=np.max(np.abs(r.imag)) if len(r) else 0
    worst=max(worst,m/(1+np.max(np.abs(r))) if len(r) else 0); cnt+=1
print(cnt,worst)
# control: random xi
bad=0
for trial in range(500):
    N=3; idx=np.arange(-N,N+1); xi=rng.normal(size=7)
    P=np.poly1d([0.0])
    for k in range(7):
        t=np.poly1d([xi[k]])
        for j in range(7):
            if j!=k: t=t*np.poly1d([-1.0,idx[j]])
        P=P+t
    if np.max(np.abs(P.r.imag))>1e-6: bad+=1
print("control nonreal",bad,"of 500")
