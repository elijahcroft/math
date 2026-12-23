# second, separately written check of the client equilibrium:
#  (1) definition-level: with loads from core.solve and consecutive intervals, every client uses a cheapest firm (exact)
#  (2) independent float solver (semismooth Newton on the boundaries, numpy) agrees
import numpy as np, random
from fractions import Fraction as F
from core import solve
random.seed(9)
def newton(x,g):
    n=len(x); x=np.array(x,float); b=np.arange(1,n)/n
    for it in range(200):
        bb=np.concatenate([[0],b,[1]])
        phi=np.abs(b-x[:-1])-np.abs(b-x[1:])
        res=g*(bb[2:]-2*bb[1:-1]+bb[:-2])-phi
        if np.max(np.abs(res))<1e-13: break
        c=np.where((b>x[:-1])&(b<x[1:]),2.0,0.0)
        J=np.zeros((n-1,n-1))
        for i in range(n-1):
            J[i,i]=-2*g-c[i]
            if i>0: J[i,i-1]=g
            if i<n-2: J[i,i+1]=g
        b=b-np.linalg.solve(J,res)
    bb=np.concatenate([[0],b,[1]]); return bb[1:]-bb[:-1], np.max(np.abs(res))
bad=0; tot=0
for _ in range(3000):
    n=random.randint(2,9); g=F(random.randint(1,200),random.randint(1,20))
    x=sorted(F(random.randint(0,24),24) for _ in range(n)); L=solve(x,g)
    b=[F(0)]
    for l in L: b.append(b[-1]+l)
    for i in range(n):
        for z in (b[i],(b[i]+b[i+1])/2,b[i+1]):
            ci=abs(z-x[i])+g*L[i]
            assert all(ci<=abs(z-x[j])+g*L[j] for j in range(n))
    Lf,res=newton([float(v) for v in x],float(g)); tot+=1
    if res<1e-12:
        assert max(abs(Lf[i]-float(L[i])) for i in range(n))<1e-9
    else: bad+=1
print('definition-level check ok on',tot,'instances; float Newton converged and agreed on',tot-bad)
