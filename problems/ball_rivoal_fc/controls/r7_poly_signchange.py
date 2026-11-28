from fractions import Fraction as F
def P(D,n,s,y): return sum(y**i for i in range(3*D*n+1))-(s+1)*sum(y**(D*(n+j)) for j in range(n+1))
def NM(D,n,s,y): return sum(y**(D*(n+j)) for j in range(n+1))/sum(y**i for i in range(3*D*n+1))
bad=0
for D in (1,2,4,8):
 for s in range(3*D+1,3*D+40,2):
  for n in (1,2,3,5,10,30):
   ys=[k/2000 for k in range(1,2000)]
   v=[P(D,n,s,y) for y in ys]; ch=sum(1 for a,b in zip(v,v[1:]) if (a>0)!=(b>0))
   q=[NM(D,n,s,y) for y in ys]; mono=all(b>a for a,b in zip(q,q[1:]))
   if ch!=1 or not mono: bad+=1; print(D,s,n,ch,mono)
print("bad",bad)
