# Program 1: exact Markov-chain recursion on (susceptibles, infectives) with Fractions.
# Q = random infection probability of an individual (finite law); q[r] = E(1-Q)^r.
# Checks: (A) step inequality of the proof for every history (m,y); (B) T_{j+1} <= b T_j;
# (C) paper's (84); (D) sign of g2-g0; (E) mixtures of sizes, sign of g0 at a bracket of R2.
from fractions import Fraction as F
from math import comb
import random, sys, time
from functools import lru_cache

def model(law, n):
    # law: list of (value, weight)
    q=[sum(w*(1-v)**r for v,w in law) for r in range(n+1)]
    qy=[[x**y for x in q] for y in range(n+1)]          # E(1-P_y)^r = q_r^y
    def trans(s,y,j):   # j of s infected by y infectives
        return comb(s,j)*sum((-1)**i*comb(j,i)*qy[y][s-j+i] for i in range(j+1))
    @lru_cache(None)
    def tail(s,y):      # expected number of later infections
        if y==0 or s==0: return F(0)
        return sum(trans(s,y,j)*(j+tail(s-j,j)) for j in range(1,s+1))
    dist={(n-1,1):F(1)}; mu=[F(1)]
    hist=set()
    for k in range(1,n):
        nd={}
        for (s,y),pr in dist.items():
            if y==0 or s==0: continue
            if pr>0: hist.add((s,y))
            for j in range(1,s+1):
                t=trans(s,y,j)
                assert t>=0
                if t: nd[(s-j,j)]=nd.get((s-j,j),0)+pr*t
        dist=nd; mu.append(sum(j*p for (s,j),p in nd.items()))
    return q,tail,mu

def check(law,n):
    q,tail,mu=model(law,n)
    assert sum(w for _,w in law)==1
    T=[sum(mu[k:]) for k in range(n+1)]
    if mu[1]==0: return None
    assert T[1]==tail(n-1,1)
    c=T[1]/mu[1]; b=1-mu[1]/T[1]
    # (A) for every m<=n-1, y>=1 with m+y<=n
    for m in range(1,n):
        for y in range(1,n-m+1):
            EP=1-q[1]**y
            assert tail(m,y)<=c*m*EP, ("A",law,n,m,y)
    for j in range(1,n): assert T[j+1]<=b*T[j], ("B",law,n,j)
    for j in range(2,n-1):
        if mu[j]>0: assert T[j+1]/mu[j]<=T[2]/mu[1], ("84",law,n,j)
    return mu,T,b

def g0(mus,al,G,l): return 1-G*sum(a*sum(m/l**(k+1) for k,m in enumerate(mu)) for a,mu in zip(al,mus))
def g2(d,al,G,l): return 1-G*sum(a*(1+(m1/(l-b)))/l for a,(m1,b) in zip(al,d))

def rlaw(rng):
    t=rng.choice(['const','two','sparse','many','near0','near1','01mix'])
    if t=='const': return [(F(rng.randint(1,99),100),F(1))]
    if t=='two':
        w=F(rng.randint(1,99),100); return [(F(rng.randint(0,100),100),w),(F(rng.randint(1,99),100),1-w)]
    if t=='sparse':
        w=F(1,rng.choice([10,100,1000,10**6])); return [(F(0),1-w),(F(rng.randint(1,1000),1000),w)]
    if t=='many':
        k=rng.randint(3,6); ws=[rng.randint(1,20) for _ in range(k)]
        return [(F(rng.randint(0,60),60),F(w,sum(ws))) for w in ws]
    if t=='near0': return [(F(1,10**rng.randint(2,8)),F(1,2)),(F(rng.randint(1,9),10**rng.randint(1,6)),F(1,2))]
    if t=='near1': return [(1-F(1,10**rng.randint(2,8)),F(1,2)),(1-F(rng.randint(1,9),10**rng.randint(1,6)),F(1,2))]
    if t=='01mix':
        a=F(1,10**rng.randint(1,5)); c=F(1,10**rng.randint(1,5))
        return [(F(0),1-a-c if a+c<1 else F(1,3)),(F(1),a if a+c<1 else F(1,3)),(F(1,2),c if a+c<1 else F(1,3))]

if __name__=="__main__":
    # paper's printed Reed-Frost n=4 means
    for i in range(1,20):
        p=F(i,20); mu=model([(p,F(1))],4)[2]
        assert mu[1:]==[3*p,3*p**2*(1-p)*(2-p**2)*1,6*p**3*(1-p)**3], (mu,p)
    print("paper n=4 Reed-Frost means reproduced")
    rng=random.Random(int(sys.argv[1]) if len(sys.argv)>1 else 1); t0=time.time(); cnt={}; mix=0; strict=0
    pool=[]
    while time.time()-t0<50:
        n=rng.choice([3,4,4,5,5,6,7,8,9,10,12]); law=rlaw(rng)
        r=check(law,n)
        if r is None: continue
        cnt[n]=cnt.get(n,0)+1
        mu,T,b=r; pool.append((n,mu,T,b))
        for l in [b+(1-b)/7 if b<1 else 1, b+F(999,1000)*(1-b), F(1001,1000),F(3,2),F(20)]:
            if l<=b: continue
            d=g2([(mu[1],b)],[F(1)],F(1),l)-g0([mu],[F(1)],F(1),l)
            if b==0: assert d==0
            else: assert (d>0)==(l>1) and d!=0
        if len(pool)>=3:                                  # mixture of sizes
            S=rng.sample(pool,min(len(pool),rng.randint(2,4)))
            ws=[rng.randint(1,30) for _ in S]; W=sum(ws)+3
            al=[F(w,W) for w in ws]+[F(3,W)]
            mus=[s[1] for s in S]+[[F(1)]]; d=[(s[1][1],s[3]) for s in S]+[(F(0),F(0))]
            bm=max(x[1] for x in d)
            for l in (F(rng.randint(101,400),100), bm+(1-bm)*F(rng.randint(1,99),100)):
                G=1/(1-g2(d,al,F(1),l))                    # choose mu_G so that R2 = l exactly
                assert g2(d,al,G,l)==0
                v=g0(mus,al,G,l)                           # g0(R2)<0 <=> R0>R2
                if bm==0: assert v==0
                elif l>1: assert v<0; strict+=1
                else: assert v>0; strict+=1
                mix+=1
    print("cases by size",dict(sorted(cnt.items())),"mixtures",mix,"strict",strict,"time",round(time.time()-t0))
