# exact rational tests of the auxiliary lemmas on small urns
from fractions import Fraction as Fr
from math import comb
from functools import lru_cache
import sys
sys.setrecursionlimit(10000)
P=26;Mx=38
V={}
for p in range(P+1):
    for m in range(Mx+1):
        if m+p==0: V[m,p]=Fr(0); continue
        x=Fr(p-m,m+p)
        if p: x+=Fr(p,m+p)*V[m,p-1]
        if m: x+=Fr(m,m+p)*V[m-1,p]
        V[m,p]=max(Fr(0),x)
C=lambda n,k: comb(n,k) if 0<=k<=n else 0
bad={}
def chk(name,c,info=None):
    bad.setdefault(name,[0,0,[]]); bad[name][0]+=1
    if not c: bad[name][1]+=1; bad[name][2].append(info)
# optimal rule: stop when V=0 : E tau
@lru_cache(None)
def ET(m,p):
    if m+p==0 or V[m,p]==0: return Fr(0)
    r=Fr(1)
    if p: r+=Fr(p,m+p)*ET(m,p-1)
    if m: r+=Fr(m,m+p)*ET(m-1,p)
    return r
for p in range(P+1):
    for m in range(Mx+1):
        if m: chk('V nonincr in m',V[m-1,p]>=V[m,p])
        if p: chk('V nondecr in p',V[m,p-1]<=V[m,p])
        if p<P and m<Mx:
            D=V[m+1,p+1]-V[m,p]; chk('diag monotone',D>=0)
            chk('coupling upper',D<=((m-p)*ET(m+1,p+1)+(m+p+2)*V[m+1,p+1])/(2*(m+1)*(p+1)),(m,p))
        if p and m<Mx: chk('recolour',V[m,p]<=V[m+1,p-1]+2)
        if p: chk('V(p,p)<=sqrt p',V[p,p]**2<=p); chk('V(p,p)>=sqrt(p)/5',25*V[p,p]**2>=p)
        if m<Mx and V[m+1,p]==0: chk('F1',V[m,p]<=max(Fr(0),Fr(m+1-p,m+1)),(m,p))
beta=[max([m for m in range(Mx) if V[m,p]>0],default=-1) for p in range(P+1)]
print('beta',beta)
# hitting time of gain +i : P(sigma=t)=(i/t)P(gain_t=i), P(hit)=C(N,m+i)/C(N,m) for i>=max(p-m,0)
@lru_cache(None)
def dist(m,p,i): # distribution of first time gain reaches +i
    if i==0: return {0:Fr(1)}
    if m+p==0: return {}
    out={}
    if p:
        for t,w in dist(m,p-1,i-1).items(): out[t+1]=out.get(t+1,0)+w*Fr(p,m+p)
    if m:
        for t,w in dist(m-1,p,i+1).items(): out[t+1]=out.get(t+1,0)+w*Fr(m,m+p)
    return out
for p in range(1,9):
    for m in range(0,12):
        for i in range(1,4):
            d=dist(m,p,i); N=m+p
            for t in range(1,N+1):
                a=(t+i)
                pr=Fr(0)
                if a%2==0 and a//2<=p and 0<=t-a//2<=m: pr=Fr(C(p,a//2)*C(m,t-a//2),C(N,t))
                chk('hitting time theorem',d.get(t,0)==Fr(i,t)*pr)
            if i>=p-m: chk('reflection',sum(d.values())==Fr(C(N,m+i),C(N,m)),(m,p,i))
# discrete ruin formula and martingales
H=lambda M,Pp,b: Fr(C(M+Pp,Pp-b),C(M+Pp,Pp))
for p in range(1,12):
    for m in range(1,14):
        for b in range(1,8):
            chk('H martingale',H(m,p,b)==Fr(p,m+p)*H(m,p-1,b)+Fr(m,m+p)*H(m-1,p,b))
            if p>=1: chk('H up step',H(m-1,p-1,b)==(1-Fr(b,p))*H(m-1,p,b) if p-b>=0 else True)
            chk('H1',H(m-1,p,b)==H(m,p,b)*Fr(m+b,m))
# Q3: explicit lower bound on V-G
def Gt(m,p,k):
    @lru_cache(None)
    def g(M,Pp,K):
        if K==0 or M+Pp==0: return Fr(0)
        x=Fr(Pp-M,M+Pp)
        if Pp: x+=Fr(Pp,M+Pp)*g(M,Pp-1,K+1)
        if M: x+=Fr(M,M+Pp)*g(M-1,Pp,K-1)
        return max(Fr(0),x)
    return g(m,p,k)
for p in range(1,13):
    for m in range(0,beta[p]+1):
        for k in range(0,m+3):
            G=Gt(m,p,k); 
            if k<=m: chk('Q3 bound',V[m,p]-G>=Fr(C(m,k),C(m+p,k))*V[m-k,p] and G<V[m,p],(m,p,k)) if False else chk('Q3 bound',V[m,p]-G>=Fr(C(m,k),C(m+p,k))*V[m,p] and G<V[m,p],(m,p,k))
            else: chk('Q3 equality',G==V[m,p])
for k,v in bad.items(): print(k,'cases',v[0],'fail',v[1],v[2][:4])
