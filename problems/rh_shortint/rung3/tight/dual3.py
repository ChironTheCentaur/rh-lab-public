"""Float exchange search for the dual of C+(A) (NOT a certificate). Fine base grid near 0, coarse far,
then repeatedly add all local maxima of |G| (refined) that exceed the LP level. Usage: A h T rounds out.json"""
import json, sys, time
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
Aq=Fraction(sys.argv[1]); hq=Fraction(sys.argv[2]); A=float(Aq); h=float(hq); T=float(sys.argv[3])
R=int(sys.argv[4]); out=sys.argv[5]
N=int(round(T/h)); j1=int(round(1/h)); J=np.arange(j1+1,N)
def cols(x):
    s=np.sinc(x*h)**2
    base=h*s+2*h*s*np.cos(2*np.pi*np.outer(x,np.arange(1,j1+1))*h).sum(1)
    return base, 2*h*s[:,None]*np.cos(2*np.pi*np.outer(x,J)*h)
def G(x,v):
    b,B=cols(x); return b+B@v
x=np.unique(np.concatenate([np.arange(0,20,0.004),np.arange(20,120,0.02)]))
nf=len(J)
for r in range(R):
    b,B=cols(x); n=len(x)
    Aub=np.block([[B,-np.ones((n,1))],[-B,-np.ones((n,1))]]); bub=np.concatenate([-b,b])
    c=np.zeros(nf+1);c[-1]=1; t0=time.time()
    res=linprog(c,A_ub=Aub,b_ub=bub,bounds=[(1-A,1)]*nf+[(0,None)],method='highs')
    assert res.status==0,res.message
    m=res.x[-1]; v=res.x[:-1]
    xs=np.arange(0,400,0.0005); g=np.abs(G(xs,v)); true=g.max()
    i=np.where((g[1:-1]>=g[:-2])&(g[1:-1]>=g[2:])&(g[1:-1]>m*(1+1e-7)))[0]+1
    print(f"round {r}: LP {m:.6f} true {true:.6f} at {xs[g.argmax()]:.4f} pts {n} new {len(i)} lp {time.time()-t0:.0f}s",flush=True)
    if len(i)==0: break
    x=np.unique(np.concatenate([x,xs[i],xs[i]-0.0002,xs[i]+0.0002]))
vq=[min(max(Fraction(round(t*10**9),10**9),1-Aq),Fraction(1)) for t in v]
json.dump(dict(A=str(Aq),h=str(hq),v=[str(t) for t in [Fraction(1)]*(j1+1)+vq],m_float=float(true),
  note='G^ knots j*h, G^(N h)=0; float exchange search (dual3.py), not certified'),open(out,'w'),indent=1)
