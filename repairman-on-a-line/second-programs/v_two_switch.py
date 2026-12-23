# Theorem B+ : orders A Lam B (A,B right clients, Lam a non-empty block of left clients in ANY order).
# exact test of: cost formula of the comparison orders, lower bound, set-function lemma, and the conclusion.
import random,sys,time
from fractions import Fraction as Fr
from itertools import permutations,combinations,product
from core import *
seed=int(sys.argv[1]); T=float(sys.argv[2]); rng=random.Random(seed); t0=time.time()
def rp():
    u=rng.random()
    return Fr(1) if u<.25 else Fr(rng.randint(1,9),10) if u<.6 else Fr(1,rng.randint(2,60)) if u<.8 else Fr(rng.randint(40,59),60)
def Zmax(A,y,p):
    z=Fr(0); none=Fr(1)
    for v in sorted(A,key=lambda v:-y[v]): z+=none*p[v]*y[v]; none*=1-p[v]
    return z
def Epos(A,yy,y,p):
    e=Fr(0); none=Fr(1)
    for v in sorted(A,key=lambda v:-y[v]): e+=none*p[v]*max(Fr(0),y[v]-yy); none*=1-p[v]
    return e
cnt=dict(inst=0,formula=0,bound=0,psi=0,concl=0)
while time.time()-t0<T:
    m=rng.randint(2,4); k=rng.randint(1,3 if m<4 else 2); n=m+k
    y=[Fr(rng.choice([rng.randint(1,6),rng.randint(1,40)])) for _ in range(m)]+[-Fr(rng.choice([rng.randint(1,6),rng.randint(1,80)])) for _ in range(k)]
    p=[rp() for _ in range(n)]; cnt['inst']+=1
    R=sorted(range(m),key=lambda v:(y[v],v)); Ls=list(range(m,n)); SR=sum(p[v]*y[v] for v in R); nR=sum(p[v] for v in R)
    for Lam in permutations(Ls):
        # statistics of the block Lam started at the root
        cL=cost_pair(Lam,y,p); nL=sum(p[v] for v in Lam); Q=1-(lambda z:z)(__import__('functools').reduce(lambda a,v:a*(1-p[v]),Lam,Fr(1)))
        tau=Fr(0)
        for act in product((0,1),repeat=k):
            if not any(act): continue
            pr=Fr(1); pos=Fr(0); t=Fr(0)
            for a,v in zip(act,Lam):
                pr*=p[v] if a else 1-p[v]
                if a: t+=abs(y[v]-pos); pos=y[v]
            tau+=pr*(t+abs(pos))
        def Psi(A):
            nB=nR-sum(p[v] for v in A); return Zmax(A,y,p)*(nL+Q*nB)+tau/2*nB
        pref=[]
        for s in range(m+1):
            o=tuple(R[:s])+Lam+tuple(R[s:]); c=cost_pair(o,y,p); assert c==SR+cL+2*Psi(R[:s]),('formula',y,p,o); cnt['formula']+=1; pref.append(c)
        for kk in range(m+1):
            for A in combinations(R,kk):
                A=list(A); B=[v for v in R if v not in A]
                lb=SR+cL+2*Psi(A)+2*(1-Q)*sum(p[v]*Epos(A,y[v],y,p) for v in B)
                isprefix=all(not(y[x]<y[b]) for b in A for x in B)
                if not isprefix: assert min(Psi(R[:s]) for s in range(m+1))<Psi(A),('psi',y,p,A); cnt['psi']+=1
                for Ao in permutations(A):
                    for Bo in permutations(B):
                        o=Ao+Lam+Bo; c=cost_pair(o,y,p)
                        if list(Ao)==A: assert c>=lb,('bound',y,p,o); cnt['bound']+=1
                        rr=[v for v in o if v<m]
                        if any(y[rr[i]]>y[rr[j]] for i in range(m) for j in range(i+1,m)):
                            assert min(pref)<c,('concl',y,p,o); cnt['concl']+=1
print('seed',seed,cnt,'all assertions passed')
