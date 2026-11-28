from fractions import Fraction as F
import math,sys
def logf(D,n,s,t):
    a=sum(math.log(t-n+i/D) for i in range(3*D*n+1))
    b=(s+1)*sum(math.log(t+j) for j in range(n+1))
    return a-b
def phi(D,n,s,t):
    return sum(1/(t-n+i/D) for i in range(3*D*n+1))-(s+1)*sum(1/(t+j) for j in range(n+1))
for D in (1,2,4):
  for s in (3*D+1,3*D+3, 4*D+1, 31, 61):
    if s%2==0: continue
    for n in (5,20,60):
      # sign changes of phi on fine grid
      ts=[n+1e-6+ (k/200.0)**2*20*n for k in range(1,4001)]
      sg=[phi(D,n,s,t)>0 for t in ts]
      ch=sum(1 for a,b in zip(sg,sg[1:]) if a!=b)
      # peak
      i=max(range(len(ts)),key=lambda k:logf(D,n,s,ts[k]))
      print(D,s,n,"changes",ch,"peak x",round(ts[i]/n,4))
