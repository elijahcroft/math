# Exact test of the sharpened inequality (E*) incl. split co-located clients. Costs by brute force over activity patterns.
#  lhs <= -2 E[(furthest active right client of C) - x] - 2 |y_x-m| p_x sum_j phi_j alpha_j/kappa_j ,   m = mean position after P
import random,sys,time
from fractions import Fraction as Fr
from check_ineq import cost
def improper(o,y,i,k):
    u,v=y[o[i]],y[o[k]]
    if (0<=v<u) or (u<v<=0): return True
    return u==v!=0 and any(y[o[t]]!=v for t in range(i+1,k))
def pair(o,y):
    for k in range(len(o)):
        for i in range(k):
            if improper(o,y,i,k):return i,k
random.seed(int(sys.argv[1]));T=float(sys.argv[2]);t0=time.time();cnt=0;typ={'skip':0,'split':0};mn=None;hist={}
PR=[Fr(1),Fr(1,2),Fr(1,1000),Fr(999,1000),Fr(1,10),Fr(9,10),Fr(1,3)]
while time.time()-t0<T:
    n=random.randint(2,7);sc=random.choice([1,2,4,30])
    y=[random.choice([-1,1])*random.randint(0 if random.random()<.3 else 1,sc)*random.choice([1,1,1,100]) for _ in range(n)]
    p=[random.choice(PR) if random.random()<.6 else Fr(random.randint(1,99),100) for _ in range(n)]
    o=list(range(n));random.shuffle(o)
    if random.random()<.5:  # structured: mostly good order, then x moved late
        o.sort(key=lambda i:abs(y[i])+random.choice([0,0,0,sc])*random.random());j=random.randrange(n);z=o.pop(j);o.insert(random.randint(j,n-1),z)
    pr=pair(o,y)
    if pr is None:continue
    i,k=pr;b,x=o[i],o[k];s=1 if y[b]>0 else -1
    P,C,S=o[:i],o[i:k],o[k+1:]
    L=[c for c in C if s*y[c]<0];R=[c for c in C if s*y[c]>0];assert len(L)+len(R)==len(C)
    assert all(s*y[r]>=s*y[b]>=s*y[x]>=0 for r in R)
    hull=[0]+[y[u] for u in P];lo,hi=min(hull),max(hull);assert all(y[c]<=lo or y[c]>=hi for c in C+[x])
    m=Fr(0)
    for u in P:m=(1-p[u])*m+p[u]*y[u]
    kap=[];al=[];r=Fr(0);nn=Fr(1)
    for c in C:
        if c in R:r+=p[c];nn*=1-p[c]
        else:kap.append(r);al.append(1-nn)
    M=[1/z for z in kap]+[Fr(0)];A=1-nn
    c0=cost(o,y,p);lhs=(cost(P+[x]+C+S,y,p)-c0)/p[x];best=cost(P+[x]+C+S,y,p)
    for q in range(1,len(L)+1):
        mu=M[q-1]-M[q];assert mu>=0
        if mu:
            F=L[:q];cc=cost(P+F+[c for c in C if c not in F]+[x]+S,y,p);best=min(best,cc);lhs+=mu*(cc-c0)
    ph=Fr(0);no=Fr(1)
    for j,l in enumerate(L):ph+=no*p[l]*al[j]/kap[j];no*=1-p[l]
    # E[ furthest active right client of C, measured from x ]
    far=Fr(0);nn=Fr(1)
    for r in sorted(R,key=lambda r:-s*y[r]): far+=nn*p[r]*(s*y[r]-s*y[x]);nn*=1-p[r]
    assert far>=A*abs(y[b]-y[x])
    bd=2*far+2*abs(y[x]-m)*p[x]*ph
    assert bd>0 and lhs<=-bd and best<c0,(o,y,p,lhs,bd)
    typ['skip' if y[b]!=y[x] else 'split']+=1;cnt+=1;hist[len(L)]=hist.get(len(L),0)+1
    q=lhs/-bd;mn=q if mn is None else min(mn,q)
print('instances',cnt,typ,'left clients in C',hist,'smallest ratio',mn)
