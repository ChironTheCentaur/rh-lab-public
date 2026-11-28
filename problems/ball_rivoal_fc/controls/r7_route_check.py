"""R7 route check (not a certificate). For f = R_n^{(D)} on t >= n:
 (1) lattice sign pattern of f(t+1)-f(t) at t = n + k + j/D, exact Fractions (one sign change = unimodal on that lattice);
 (2) sandwich |r^(j) - r^(D)| <= max f, and max f / r^(D) (should -> 0 like n^{-1/2}), mpmath 60 digits."""
from fractions import Fraction as Fr
import mpmath as mp, math, sys
mp.mp.dps=60
def fexact(D,n,s,t):
    num=Fr(1)
    for i in range(3*D*n+1): num*= (t-n+Fr(i,D))
    den=Fr(1)
    for j in range(n+1): den*=(t+j)**(s+1)
    return Fr(D)**(6*(D-1)*n)*Fr(math.factorial(n))**(s-(3*D-1))*num/den
def logf(D,n,s,t):
    t=mp.mpf(t)
    a=sum(mp.log(t-n+mp.mpf(i)/D) for i in range(3*D*n+1))
    b=(s+1)*sum(mp.log(t+j) for j in range(n+1))
    return 6*(D-1)*n*mp.log(D)+(s-(3*D-1))*mp.log(mp.factorial(n))+a-b
def r(D,n,s,j,K):
    return mp.fsum(mp.e**logf(D,n,s,n+k+mp.mpf(j)/D) for k in range(K) if not (k==0 and j==0))
rows=[]
for D,s in ((2,73),(4,197),(2,7),(4,13)):
  for n in (5,10,20,40):
    for j in (1,D//2,D):
      if n<=20:
        vals=[fexact(D,n,s,n+k+Fr(j,D)) for k in range(0,6*n)]
        sg=[(b>a) for a,b in zip(vals,vals[1:])]
        ch=sum(1 for a,b in zip(sg,sg[1:]) if a!=b)
      else: ch='-'
    K=40*n
    ts=[n+mp.mpf(k)/50 for k in range(1,50*8*n)]
    mx=max(mp.e**logf(D,n,s,t) for t in ts[::7])
    rD=r(D,n,s,D,K); r1=r(D,n,s,1,K)
    rows.append((D,s,n,ch,mp.nstr(r1/rD,8),mp.nstr(abs(r1-rD)/mx,4),mp.nstr(mx/rD,4)))
    print(*rows[-1],flush=True)
