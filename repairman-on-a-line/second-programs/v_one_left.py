# Theorem B (one client on the left): exact end-to-end test + tests of each step of the proof.
import random,sys,time
from fractions import Fraction as Fr
from itertools import permutations,combinations
from core import *
seed=int(sys.argv[1]); T=float(sys.argv[2]); mmax=int(sys.argv[3]); rng=random.Random(seed); t0=time.time()
def rp():
    u=rng.random()
    return Fr(1) if u<.25 else Fr(rng.randint(1,9),10) if u<.6 else Fr(1,rng.randint(2,60)) if u<.8 else Fr(rng.randint(40,59),60)
def Zmax(A,y,p):
    # E max active position of A (0 if none)
    z=Fr(0); none=Fr(1)
    for v in sorted(A,key=lambda v:-y[v]): z+=none*p[v]*y[v]; none*=1-p[v]
    return z
def Epos(A,yy,y,p):
    # E (M_A - yy)^+ by enumeration over which client is the max
    e=Fr(0); none=Fr(1)
    for v in sorted(A,key=lambda v:-y[v]): e+=none*p[v]*max(Fr(0),y[v]-yy); none*=1-p[v]
    return e
inst=orders=0; chk=dict(formula=0,bound=0,psi=0,e2e=0,scen=0,ties=0)
while time.time()-t0<T:
    m=rng.randint(2,mmax); n=m+1
    ys=[Fr(rng.choice([rng.randint(1,6),rng.randint(1,40)])) for _ in range(m)]
    if rng.random()<.5: ys=list(set(ys)); m=len(ys); n=m+1
    if m<2: continue
    a=Fr(rng.choice([rng.randint(1,6),rng.randint(1,60),rng.randint(1,300)]),rng.choice([1,1,7]))
    y=ys+[-a]; p=[rp() for _ in range(n)]; L=m; q=p[L]; inst+=1
    R=sorted(range(m),key=lambda v:(y[v],v)); SR=sum(p[v]*y[v] for v in R); nR=sum(p[v] for v in R)
    def Psi(A):
        nB=nR-sum(p[v] for v in A); return Zmax(A,y,p)*(1+nB)+a*nB
    # skip-free orders: only the position of the left client matters up to order among equal positions
    best_sf=None; best_skip=None
    allc={}
    for o in permutations(range(n)):
        c=cost_pair(o,y,p); allc[o]=c; orders+=1
        if has_skip(o,y):
            if best_skip is None or c<best_skip: best_skip=c
        else:
            if best_sf is None or c<best_sf: best_sf=c
    if best_skip is not None:
        assert best_skip>best_sf,('E2E FAIL',y,p); chk['e2e']+=1
    # formula for skip-free orders
    for s in range(m+1):
        o=tuple(R[:s])+(L,)+tuple(R[s:]); A=R[:s]
        f=SR+q*a+2*q*Psi(A); assert f==allc[o],('formula',y,p,s); chk['formula']+=1
    # lower bound for A sorted, B arbitrary; and Psi lemma
    for k in range(m+1):
        for A in combinations(R,k):
            A=list(A); B=[v for v in R if v not in A]
            lb=SR+q*a+2*q*Psi(A)+2*(1-q)*sum(p[v]*Epos(A,y[v],y,p) for v in B)
            for Bo in permutations(B):
                o=tuple(A)+(L,)+Bo; assert allc[o]>=lb,('bound',y,p,o); chk['bound']+=1
            pre=all(not(y[x]<y[b]) for b in A for x in B)
            if not pre:
                mn=min(Psi(R[:s]) for s in range(m+1)); assert mn<Psi(A),('psi',y,p,A); chk['psi']+=1
    if inst%7==0 and n<=5:
        for o in list(allc)[::max(1,len(allc)//20)]:
            assert cost_scen(o,y,p)==allc[o]; chk['scen']+=1
print('seed',seed,'instances',inst,'orders',orders,chk,'all assertions passed')
