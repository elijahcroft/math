# Exact checks (Fractions) of every step of the proof (README.md).  usage: python check_lemmas.py seed seconds
import random,sys,time
from fractions import Fraction as F
from math import comb,factorial as fac
from core import M,afun,Afun
random.seed(int(sys.argv[1])); T0=time.time(); LIM=float(sys.argv[2])
def Psi(m,lam,gam,d,j,l,phL,phG):
    # brute recursion: N=d-l outsiders, no lam-edge into J (|J|=j), all gam-reach L.  independent of the path formula
    # total(no lam into J)=sum_k C(N,k) [k of them reach, rest have no gam-edge to L or the k]
    N=d-l
    if N<0: return F(0)
    A=[]
    for k in range(N+1):
        A.append(phL(j)**k-sum(comb(k,i)*A[i]*phG(l+i)**(k-i) for i in range(k)))
    return A[N]/fac(N)
cnt=dict(cases=0,path=0,B=0,ST=0,mono=0,omega=0,main=0)
minrel=None
while time.time()-T0<LIM:
    k=random.choice([1,2,2,2,3])
    rho=F(random.choice([1,1,2,5,9,19,99]),1); rho=rho/(rho+1)
    ts=random.sample([0,1,2,3,5,10,30],k)
    if ts==[0]: continue
    w=[random.choice([1,1,3,10,100,1000,10**5]) for _ in ts]
    m=M(rho,[(t,F(x,sum(w))) for t,x in zip(ts,w)])
    n=random.randint(2,10); lam=random.randint(1,4); gam=lam+random.randint(1,8)
    pig=random.choice([F(1,1000),F(1,10),F(1,2),F(9,10),F(99,100),F(99999,100000)])
    phL=lambda x:m.phi(lam*x)[0]
    phG=lambda x:m.phi(gam*x)[0]
    cnt['cases']+=1
    # Psi path formula
    d=n; j=random.randint(0,d-1); l=random.randint(max(j,1),d)
    def path(d,j,l):
        if l==d: return F(1)
        J0=phL(j)-phG(l); cur={z:J0**(z-l)/fac(z-l) for z in range(l+1,d+1)}
        for i in range(l+1,d):
            Q=phG(i-1)-phG(i); new={}
            for z,v in cur.items():
                for z2 in range(max(z,i+1),d+1): new[z2]=new.get(z2,0)+v*Q**(z2-z)/fac(z2-z)
            cur=new
        return cur[d]
    assert path(d,j,l)==Psi(m,lam,gam,d,j,l,phL,phG); cnt['path']+=1
    # Lemma B
    P={(e,j,l):Psi(m,lam,gam,e,j,l,phL,phG) for e in range(1,n+1) for j in range(e+1) for l in range(max(j,1),e+1)}
    for e in range(1,n):
        for j in range(e):
            for l in range(max(j,1),e):
                assert P[e+1,j,l]*P[e,j,l+1]<=P[e+1,j,l+1]*P[e,j,l]; cnt['B']+=1
    # ST
    al=afun(m,lam,n); ag=afun(m,gam,n)
    law={d:[comb(d-1,b-1)*al[b]*P[d,b,b]*fac(d-b)/ag[d] for b in range(1,d+1)] for d in range(1,n+1)}
    for d in range(1,n+1): assert sum(law[d])==1
    for d in range(1,n):
        assert all(sum(law[d+1][:y])<=sum(law[d][:y]) for y in range(1,d+1)); cnt['ST']+=1
    # P^D by the triangular equations, mu by its own recursion ; check identity E[S mu_S]/n = E[X_lam pi^X_gam]
    def PD(g,pi):
        p={}
        for v in range(n+1): # sum_{v<=k} C(n-v,k-v) P_v / (phi(g(n-k))^v pi^{n-k}) = C(n,k)
            p[v]=(comb(n,v)-sum(comb(n-u,v-u)*p[u]/(m.phi(g*(n-v))[0]**u*pi**(n-v)) for u in range(v)))*(m.phi(g*(n-v))[0]**v*pi**(n-v))
        return p
    mu=[F(0)]+[sum(x*comb(k-1,x-1)*al[x]*phL(x)**(k-x) for x in range(1,k+1)) for k in range(1,n+1)]
    pg=PD(gam,pig); assert sum(pg.values())==1
    s=sum((n-v)*pg[v] for v in pg)/n
    val=sum(F(n-v,n)*pg[v]*mu[n-v] for v in pg)
    e=[sum((y+1)*q for y,q in enumerate(law[d])) for d in range(1,n+1)]
    wt=[comb(n-1,d-1)*ag[d]*phG(d)**(n-d)*pig**d for d in range(1,n+1)]
    assert s==sum(wt) and val==sum(a*b for a,b in zip(wt,e))
    # main: compare with household rate lam at the same s (rational upper bracket)
    wl=[comb(n-1,d-1)*al[d]*phL(d)**(n-d) for d in range(1,n+1)]
    S=lambda p:sum(x*p**(i+1) for i,x in enumerate(wl))
    lo,hi=F(0),F(1)
    bits=1
    while True:
        for _ in range(30):
            mid=(lo+hi)/2
            if S(mid)>=s: hi=mid
            else: lo=mid
        v0=sum((i+1)*x*hi**(i+1) for i,x in enumerate(wl))
        v1=sum((i+1)*x*lo**(i+1) for i,x in enumerate(wl))
        if v0<val: break
        assert v1<val,('COUNTEREXAMPLE',rho,m.law,n,lam,gam,pig)
        bits+=1
        if bits>12: print('undecided',rho,m.law,n,lam,gam,pig,float(val/v0-1)); break
    cnt['main']+=1
    r=float(val/v0-1); 
    if minrel is None or r<minrel: minrel=r
print(cnt,'smallest relative gap',minrel)
