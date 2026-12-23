# Burden et al.: Conjecture 5.1, their lemma (28), Conjecture 4.1. Exact Fractions.
from fractions import Fraction as F
from functools import lru_cache
from math import comb
from itertools import product
def table(r,w,nmax,Rm,Wm):
    E={}
    for n in range(nmax+1):
        for R in range(Rm+1):
            for W in range(Wm+1):
                if n==0 or R+W==0: E[n,R,W]=F(0); continue
                v=F(0)
                if W: v+=F(W,R+W)*(1+w*E[n-1,R,W-1]+(1-w)*E[n-1,R,W])
                if R: v+=F(R,R+W)*(r*E[n-1,R-1,W]+(1-r)*E[n-1,R,W])
                E[n,R,W]=v
    return E
g=[F(0),F(1,7),F(1,3),F(1,2),F(4,5),F(1)]; m=7
T={(r,w):table(r,w,m,m,m) for r,w in product(g,g)}
c=b=l=lb=0
for (r,w),E in T.items():
    for n in range(2,m+1):
        for R in range(n,m+1):
            for W in range(n,m+1):
                c+=1; b+= not (T[F(0),F(1)][n,R,W]<=E[n,R,W]<=T[F(1),F(0)][n,R,W])
                l+=1; lb+= not (E[n-1,R,W-1]<E[n-1,R,W])
# monotone in each parameter
mb=0
for n in range(2,m+1):
    for R in range(n,m+1):
        for W in range(n,m+1):
            for i in range(len(g)):
                for j in range(len(g)-1):
                    mb+= not (T[g[i],g[j]][n,R,W]>=T[g[i],g[j+1]][n,R,W]); mb+= not (T[g[j],g[i]][n,R,W]<=T[g[j+1],g[i]][n,R,W])
print("Conj 5.1 cases",c,"violations",b,"| lemma (28) cases",l,"violations",lb,"| monotone violations",mb)
q=lambda n: sum(F(comb(n,k)*(-1)**(k-1)*k**(k-1),(n+k)**k) for k in range(1,n+1))
E=table(F(0),F(1),14,14,14)
print("closed form = recursion n<=14:",all(2*(1-q(n))==2*E[n,n,n]/n for n in range(1,15)))
prev=None; ok=True
for n in range(1,161):
    x=q(n)
    if prev is not None and not x>prev: ok=False; print("fail",n)
    prev=x
print("q_n strictly increasing for n<=160 (exact):",ok, float(2*(1-prev)))
