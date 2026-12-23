import random
from fractions import Fraction as Fr
from math import comb,sqrt,log
from core import deltas
# (a) exact sign for the log-convex example
n=40; phi=[max(Fr(47,50)**k,Fr(3,25)) for k in range(n+2)]
g=[Fr(0)]*(n+2)
for k in range(1,n+2): g[k]=1-sum(comb(k-1,j-1)*g[j]*phi[j]**(k-j) for j in range(1,k))
f=lambda m:sum(k*(k-1)*comb(m,k)*g[k]*phi[k]**(m-k) for k in range(2,m+1))
d=f(41)-2*f(40)+f(39); print('log-convex example n=40: Delta =',float(d),'exactly negative',d<0,'min g>0',min(g[1:])>0)
# (b) fixed unequal numbers of contacts, one multiset V of out-degrees
def Dbar(V,n):
    from functools import lru_cache
    ds=sorted(set(V)); cnt=tuple(V.count(x) for x in ds); r=len(ds)
    kap=lambda d,b: Fr(comb(n-b,d),comb(n,d)) if n-b>=d else Fr(0)
    def subs(M):
        out=[((),1)]
        for c in M: out=[(m+(j,),w*comb(c,j)) for m,w in out for j in range(c+1)]
        return out
    @lru_cache(None)
    def G(M):
        s=Fr(1)
        for m,w in subs(M):
            if m!=M:
                x=w*G(m)
                for i in range(r): x*=kap(ds[i],sum(m)+1)**(M[i]-m[i])
                s-=x
        return s
    def e(M):
        s=Fr(0)
        for m,w in subs(M):
            x=w*G(m)*(sum(m)+1)
            for i in range(r): x*=kap(ds[i],sum(m)+1)**(M[i]-m[i])
            s+=x
        return s
    def eb(size): return sum(w*e(m) for m,w in subs(cnt) if sum(m)==size)/comb(n+1,size)
    return (n+1)*eb(n)-2*n*eb(n-1)+(n-1)*eb(n-2)
print('n=10 (2^9,10,10):',float(Dbar([2]*9+[10,10],10)))
for n in (11,12): print('n=%d (2^%d,n,n):'%(n,n-1),float(Dbar([2]*(n-1)+[n,n],n)),flush=True)
# (c) Theorem 2 on random laws + how far its criterion reaches for constant T
random.seed(7); bad=0;cnt=0
for t in range(1500):
    n=random.randint(2,14); m=random.randint(1,4); w=[random.random() for _ in range(m)]; s=sum(w); p=[random.random()**random.choice([1,4]) for _ in range(m)]
    Ep=sum(a*b for a,b in zip(w,p))/s; c=min(1,random.random()/(n*Ep)*1.0) if n*Ep>1 else 1
    p=[c*x for x in p]
    if n*sum(a*b for a,b in zip(w,p))/s>1: continue
    phi=[1.0]+[sum(a*(1-b)**k for a,b in zip(w,p))/s for k in range(1,n+2)]
    De,F=deltas(phi,n+1); cnt+=1; bad+=De[n-1]<=0
print('Theorem 2 random cases',cnt,'bad',bad)
rho=lambda n,k:(1/(n+1))*((n+1-k)-sqrt(k*(n+1-k)/n))
for n in (10,60,100,1000):
    lo=0;hi=1
    for _ in range(60):
        q=(lo+hi)/2
        if all((1-q)**k>=rho(n,k) for k in range(1,n)): lo=q
        else: hi=q
    a=lo; lo=0;hi=1
    def ok(p):
        q=1-p; s=0
        for j in range(1,n-1):
            lt=(__import__('math').lgamma(n-2)-__import__('math').lgamma(j)-__import__('math').lgamma(n-1-j))+j*(n-1-j)*log(q)
            s+=__import__('math').exp(min(lt,50))
        return (n-1)*(n-2)*s<=2*p
    for _ in range(50):
        q=(lo+hi)/2
        if ok(q): hi=q
        else: lo=q
    print('constant T, n=%d: covered for n p <= %.3f and n p >= %.2f'%(n,n*a,n*hi))
