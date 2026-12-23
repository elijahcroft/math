# Program 1: exact check, from the paper's own equations, of every inequality/identity used in result.md.
# phi[m] = E exp(-m lamL T_I).  Paper (2.5) gives P^D; mu_k from (2.5)-type equation with one initial infective.
from fractions import Fraction as F
from math import comb
import random, time
def PD_paper(n,phi,pi):            # paper eq (2.5), solved for P_{n,v} one after another
    P=[]
    for v in range(n+1):
        c=phi[n-v]
        acc=sum(comb(n-i,v-i)*P[i]/(c**i*pi**(n-v)) for i in range(v))
        P.append((comb(n,v)-acc)*c**v*pi**(n-v))
    return P
def mu_paper(k,phi):               # mean outbreak size in household of k, 1 initial infective (Ball 1986 system)
    if k==0: return F(0)
    s=k-1; P=[]
    for j in range(s+1):
        c=phi[s-j]
        acc=sum(comb(s-i,j-i)*P[i]/c**(i+1) for i in range(j))
        P.append((comb(s,j)-acc)*c**(j+1))
    assert sum(P)==1
    return 1+sum(j*p for j,p in enumerate(P))
def anc_law(n,phi):                # law of number C of ancestors of vertex 1: P(C_n=k)=C(n-1,k-1) phi_k^{n-k} c_k
    c=[None]
    for m in range(1,n+1):
        c.append(1-sum(comb(m-1,k-1)*phi[k]**(m-k)*c[k] for k in range(1,m)))
    return [F(0)]+[comb(n-1,k-1)*phi[k]**(n-k)*c[k] for k in range(1,n+1)]
def check(n,phi,pi):
    PD=PD_paper(n,phi,pi); assert sum(PD)==1 and min(PD)>=0
    mu=[mu_paper(k,phi) for k in range(n+1)]
    s=1-sum(v*p for v,p in enumerate(PD))/F(n)
    LD=sum((1-F(v,n))*PD[v]*mu[n-v] for v in range(n+1))
    LU=sum((1-F(v,n))*comb(n,v)*(1-s)**v*s**(n-v)*mu[n-v] for v in range(n+1))
    a=anc_law(n,phi)
    assert s==sum(a[k]*pi**k for k in range(n+1))               # s = E pi^C
    assert LD==sum(k*a[k]*pi**k for k in range(n+1))            # Step 1 identity
    phi2=[F(1)]+[1-s+s*phi[m] for m in range(1,n+1)]
    b=anc_law(n,phi2)
    assert LU==s*sum(k*b[k] for k in range(n+1))                # Step 2 identity
    tl=tr=F(0); strict=False
    for k in range(n,1,-1):                                     # Step 4: stochastic domination, all levels
        tl+=a[k]*pi**k/s; tr+=b[k]
        assert tl>=tr
        if k==2: assert tl>tr
    assert LD>LU
    return float((LD-LU)/LU)
if __name__=="__main__":
    random.seed(7); t=time.time(); cnt=0
    pis=[F(1,1000),F(1,20),F(1,4),F(1,2),F(3,4),F(19,20),F(999,1000)]
    for n in [2,3,4,5,6,8,11,15]:
        fams=[]
        for p in [F(1,100),F(1,10),F(1,3),F(9,10)]:
            fams.append([(1-p)**m for m in range(n+1)])                  # constant T
            fams.append([1/(1+m*p/(1-p)) for m in range(n+1)])           # exponential T
        for w,q in [(F(1,50),F(0)),(F(1,50),F(1,3)),(F(1,4),F(1,100)),(F(1,2),F(0)),(F(9,10),F(1,10))]:
            fams.append([F(1)]+[w*q**m+(1-w) for m in range(1,n+1)])     # most never infectious
        for _ in range(6):                                               # random 3-point T
            w=[random.randint(1,30) for _ in range(3)]; W=sum(w)
            q=[F(random.randint(0,40),40) for _ in range(3)]
            if all(x==1 for x in q): q[0]=F(1,2)
            fams.append([F(1)]+[sum(F(x,W)*y**m for x,y in zip(w,q)) for m in range(1,n+1)])
        mn=9
        for ph in fams:
            if ph[-1]==0: continue
            for pi in pis: mn=min(mn,check(n,ph,pi)); cnt+=1
        print(n,"ok, cases so far",cnt,"smallest relative gap",mn,round(time.time()-t,1),flush=True)
