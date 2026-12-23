# the 4-vertex example as a polynomial in r (exact, evaluation at many integers + Newton interpolation)
from exact1 import *
import random
def num(be,ga):
    # N(r)=det*sum is a polynomial of degree <=14 ; get it by interpolation of det(A) and det*sum
    W=G4(be,ga); n=4
    def detsum(r):
        N=16;m=14;A=[[Fr(0)]*m for _ in range(m)]
        for S in range(1,15):
            for y in range(4):
                if S>>y&1: c=sum((W[x][y] for x in range(4) if not S>>x&1),Fr(0)); S2=S^1<<y
                else: c=r*sum((W[x][y] for x in range(4) if S>>x&1),Fr(0)); S2=S|1<<y
                A[S-1][S-1]+=c
                if S2 not in(0,15): A[S-1][S2-1]-=c
        d=Fr(1)
        for k in range(m):
            p=next(i for i in range(k,m) if A[i][k]!=0)
            if p!=k: A[p],A[k]=A[k],A[p]; d=-d
            d*=A[k][k]
            for i in range(k+1,m):
                f=A[i][k]/A[k][k]
                if f: A[i]=[a-f*b for a,b in zip(A[i],A[k])]
        return d
    xs=[Fr(i) for i in range(1,18)]; out=[]
    for f in (lambda r:detsum(r),lambda r:detsum(r)*test(W,r)[0]):
        ys=[f(x) for x in xs]; k=len(xs); c=ys[:]
        for j in range(1,k):
            for i in range(k-1,j-1,-1): c[i]=(c[i]-c[i-1])/(xs[i]-xs[i-j])
        p=[Fr(0)]
        for i in range(k-1,-1,-1):
            q=[Fr(0)]+p
            for t in range(len(p)): q[t]-=xs[i]*p[t]
            q[0]+=c[i]; p=q
        while p and p[-1]==0: p.pop()
        out.append(p)
    return out
for be,ga in ((Fr(1,100),Fr(1,300)),(Fr(1,50),Fr(1,150)),(Fr(1,20),Fr(1,60))):
    D,P=num(be,ga); print(be,ga,'det signs',''.join('+' if a>0 else '-' if a<0 else '0' for a in D),' N signs',''.join('+' if a>0 else '-' if a<0 else '0' for a in P))
    lo,hi=Fr(0),Fr(1)
    ev=lambda r:sum(a*r**(i-3) for i,a in enumerate(P) if i>=3)
    for _ in range(40):
        mid=(lo+hi)/2
        if ev(mid)<0: lo=mid
        else: hi=mid
    print('  root R0 ~',float(lo),' N/r^3 at 0:',float(P[3]/D[0]) if D[0] else None)
