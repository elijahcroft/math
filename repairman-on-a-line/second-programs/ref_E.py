# Referee test 1: inequality (E) of rep_a on whole instances (prefix P and tail S included), and the Theorem end to end.
# Own code: costs from core.cost_pair (checked against scenario enumeration), definitions re-implemented from the text of result.md.
import random,sys,time
from fractions import Fraction as Fr
from itertools import permutations,product
from core import *
seed=int(sys.argv[1]); T=float(sys.argv[2]); nmax=int(sys.argv[3]); mode=sys.argv[4] if len(sys.argv)>4 else 'rand'
rng=random.Random(seed); t0=time.time()
def rp():
    u=rng.random()
    return Fr(1) if u<.25 else Fr(rng.randint(1,9),10) if u<.5 else Fr(1,rng.randint(20,1000)) if u<.75 else Fr(rng.randint(990,999),1000)
def improper(o,y,i,j):
    u,v=o[i],o[j]
    if 0<=y[v]<y[u] or y[u]<y[v]<=0: return True
    return y[u]==y[v]!=0 and any(y[o[t]]!=y[u] for t in range(i+1,j))
def first_pair(o,y):
    for j in range(len(o)):
        for i in range(j):
            if improper(o,y,i,j): return i,j
    return None
cnt=dict(inst=0,E=0,e2e=0,k3=0,ties=0,root=0,minratio=None,strict_only_second=0)
while time.time()-t0<T:
    n=rng.randint(3,nmax)
    if mode=='struct':   # many left clients interleaved, ties, root clients
        ys=[rng.choice([-1,-1,-2,-3,-7,1,2,2,5,0]) if rng.random()<.6 else rng.randint(-30,30) for _ in range(n)]
    else:
        ys=[rng.choice([-1,1,1])*rng.choice([rng.randint(0,6),rng.randint(1,100)]) for _ in range(n)]
    y=[Fr(v) for v in ys]; p=[rp() for _ in range(n)]; cnt['inst']+=1
    perms=list(permutations(range(n)))
    if n<=6:
        tab={o:cost_pair(o,y,p) for o in perms}; best=min(tab.values())
        for o,c in tab.items():
            if c==best: assert first_pair(o,y) is None,('E2E',ys,p,o)
        cnt['e2e']+=1; sample=perms if n<=5 else rng.sample(perms,200)
    else:
        tab=None; sample=rng.sample(perms,60)
    for o in sample:
        fp=first_pair(o,y)
        if fp is None: continue
        i,j=fp; sgn=1 if y[o[i]]>0 else -1
        yy=[sgn*v for v in y]                       # mirror so that y_b>0
        P=o[:i]; C=o[i:j]; x=o[j]; S=o[j+1:]; b=o[i]
        F=lambda oo: cost_pair(oo,yy,p)
        F0=F(o)
        ls=[c for c in C if yy[c]<0]; R=[c for c in C if yy[c]>0]
        assert all(yy[c]!=0 for c in C)
        k=len(ls)
        kap=[sum(p[r] for r in C[:C.index(l)] if yy[r]>0) for l in ls]
        M=[1/kk for kk in kap]+[Fr(0)]
        lhs=(F(P+(x,)+C+S)-F0)/p[x]
        for m in range(1,k+1):
            Tm=P+tuple(ls[:m])+tuple(c for c in C if c not in ls[:m])+(x,)+S
            assert M[m-1]-M[m]>=0
            lhs+=(M[m-1]-M[m])*(F(Tm)-F0)
        # right side
        EY=Fr(0); none=Fr(1)
        for r in sorted(R,key=lambda r:-yy[r]): EY+=none*p[r]*max(Fr(0),yy[r]-yy[x]); none*=1-p[r]
        m0=Fr(0); z=Fr(1)
        for w in reversed(P): m0+=z*p[w]*yy[w]; z*=1-p[w]
        s2=Fr(0); noneL=Fr(1)
        for idx,l in enumerate(ls):
            phi=noneL*p[l]; noneL*=1-p[l]
            al=1
            for r in C[:C.index(l)]:
                if yy[r]>0: al*=1-p[r]
            al=1-al; s2+=phi*al/kap[idx]
        rhs=-2*EY-2*(yy[x]-m0)*p[x]*s2
        assert lhs<=rhs<0,('E FAILS',ys,[str(q) for q in p],o,lhs,rhs)
        cnt['E']+=1; cnt['k3']+=k>=3; cnt['ties']+=(yy[b]==yy[x]); cnt['root']+=(yy[x]==0); cnt['strict_only_second']+=(EY==0)
        r=lhs/rhs
        if cnt['minratio'] is None or r<cnt['minratio']: cnt['minratio']=r
cnt['minratio']=float(cnt['minratio']); print('seed',seed,mode,cnt,'all assertions passed')
