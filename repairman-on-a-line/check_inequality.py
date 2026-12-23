# own exact test of inequality (E): costs only from the definition (all activity patterns, all legs).
from repairman_own_lib import cost,table
from fractions import Fraction as F
from itertools import product
import random,time
def improper(o,y,i,j):   # places i<j in the order
    a,b=y[o[i]],y[o[j]]
    if (0<=b<a) or (a<b<=0): return True
    return a==b!=0 and any(y[o[m]]!=a for m in range(i+1,j))
def check(o,y,p):
    n=len(o); pr=None
    for j in range(n):
        for i in range(j):
            if improper(o,y,i,j): pr=(i,j); break
        if pr: break
    if not pr: return None
    i,j=pr
    if y[o[i]]<0: y=[-v for v in y]
    T=table(y,p); P,C,x,S=o[:i],o[i:j],o[j],o[j+1:]; b=C[0]
    L=[c for c in C if y[c]<0]; R=[c for c in C if y[c]>0]; assert len(L)+len(R)==len(C)
    pos=lambda c: C.index(c); base=cost(o,y,T); k=len(L)
    kap=[sum(p[r] for r in R if pos(r)<pos(l)) for l in L]; M=[1/v for v in kap]+[F(0)]
    prod=lambda it: __import__('functools').reduce(lambda a,b:a*b,it,F(1))
    al=[1-prod(1-p[r] for r in R if pos(r)<pos(l)) for l in L]; ph=[p[l]*prod(1-p[q] for q in L[:t]) for t,l in enumerate(L)]
    # mean position after P and E (Y-y_x)^+ from the definition
    m0=F(0); q=F(1)
    for c in reversed(P): m0+=q*p[c]*y[c]; q*=1-p[c]
    ey=F(0); q=F(1)
    for r in sorted(R,key=lambda r:-y[r]): ey+=q*p[r]*(y[r]-y[x]); q*=1-p[r]
    costs=[cost(P+(x,)+C+S,y,T)]+[cost(P+tuple(L[:m])+tuple(c for c in C if c not in L[:m])+(x,)+S,y,T) for m in range(1,k+1)]
    lhs=(costs[0]-base)/p[x]+sum((M[m-1]-M[m])*(costs[m]-base) for m in range(1,k+1))
    rhs=-2*ey-2*(y[x]-m0)*p[x]*sum(ph[t]*al[t]/kap[t] for t in range(k))
    assert lhs<=rhs<0 and min(costs)<base,(o,y,p,lhs,rhs)
    return lhs==rhs,k,len(P),len(S)
rng=random.Random(77); t=time.time(); n=eq=0; ks={}
while time.time()-t<75:
    m=rng.choice((3,4,5,6)); y=[rng.choice((-1,1))*rng.randint(0,7) for _ in range(m)]; p=[F(rng.choice((1,2,3,5,8,9,10,10)),10) for _ in range(m)]
    o=list(range(m)); rng.shuffle(o); r=check(tuple(o),y,p)
    if r: n+=1; eq+=r[0]; ks[r[1]]=ks.get(r[1],0)+1
print("orders with an improper pair:",n,"all satisfy (E); equality in",eq,"; number of left clients in C:",dict(sorted(ks.items())))
y=[10,-10,9]
