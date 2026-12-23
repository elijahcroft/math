# 1) Keep-or-Exchange: own check on a grid-free basis with exact piecewise polynomials is not needed; check roots, best replies and search for unequal equilibria numerically
import random
from fractions import Fraction as F
def root(n):
    lo,hi=0.0,1.0
    for _ in range(80):
        m=(lo+hi)/2
        if n*m**(2*n-2)+(n-1)*m**(2*n-1)<1: lo=m
        else: hi=m
    return lo
def reply(ts,N=4000):   # threshold solving G(x)=int G, midpoint rule
    G=lambda x: __import__('math').prod(t*x+max(0.0,x-t) for t in ts)
    I=sum(G((k+.5)/N) for k in range(N))/N; lo,hi=0.0,1.0
    for _ in range(40):
        m=(lo+hi)/2
        if G(m)<I: lo=m
        else: hi=m
    return lo
rng=random.Random(3)
for n in range(2,7):
    a=root(n); err=abs(reply([a]*(n-1))-a); far=0
    for _ in range(12):
        t=[rng.random() for _ in range(n)]
        for _ in range(60):
            for i in range(n): t[i]=reply(t[:i]+t[i+1:],400)
        far=max(far,max(abs(x-a) for x in t))
    print("n",n,"threshold %.6f"%a,"best-reply error %.1e"%err,"farthest end point of 12 random starts %.1e"%far)
# 2) urn: exact E_{r,w}(n,R,W) by recursion
from functools import lru_cache
def E(r,w):
    @lru_cache(None)
    def e(n,R,W):
        if n==0 or R+W==0: return F(0)
        s=F(0)
        if W: s+=F(W,R+W)*(1+w*e(n-1,R,W-1)+(1-w)*e(n-1,R,W))
        if R: s+=F(R,R+W)*(r*e(n-1,R-1,W)+(1-r)*e(n-1,R,W))
        return s
    return e
lo=E(F(0),F(1)); hi=E(F(1),F(0)); c=b=0
for r in range(0,6):
    for w in range(0,6):
        e=E(F(r,5),F(w,5))
        for R in range(2,9):
            for W in range(2,9):
                for n in range(2,min(R,W)+1): c+=1; b+=not (lo(n,R,W)<=e(n,R,W)<=hi(n,R,W))
print("urn cases",c,"violations",b)
v=[2*lo(n,n,n)/n for n in range(1,61)]; print("c(n,n,n) falls up to 60:",all(x>y for x,y in zip(v,v[1:])),float(v[-1]))
