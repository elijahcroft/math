# checks every numbered statement of the proof on single cuts, by enumeration in exact fractions
import random,sys,time
from fractions import Fraction as Fr
from itertools import product
def stats(order,far,act):
    """steps on one cut: list D_i for active i, D (far->near), U (near->far), F (ends far)"""
    side=0;D=U=0;Di={}
    for i in order:
        if act[i]:
            if side==1 and not far[i]:D+=1
            if side==0 and far[i]:U+=1
            side=1 if far[i] else 0;Di[i]=D
    return Di,D,U,side
def K_direct(order,far,act,mN,mF):
    t=0;side=0;c=Fr(0)
    for i in order:
        if act[i]:
            if side!=far[i]:t+=1;side=far[i]
            c+=t
    return c+(mN+mF)*t+(mN if side else mF)
def avg(f,ids,p):
    tot=None
    for a in product((0,1),repeat=len(ids)):
        act=dict(zip(ids,a));w=Fr(1)
        for i in ids:w*=p[i] if act[i] else 1-p[i]
        if w==0:continue
        v=f(act)
        tot=[w*z for z in v] if tot is None else [s+w*z for s,z in zip(tot,v)]
    return tot
random.seed(int(sys.argv[1]));T=float(sys.argv[2]);t0=time.time();cnt=[0,0,0]
PR=[Fr(1),Fr(1,2),Fr(1,1000),Fr(999,1000),Fr(1,10),Fr(9,10)]
while time.time()-t0<T:
    N=random.randint(1,6);ty=['R']+[random.choice('LR') for _ in range(N-1)]
    C=list(range(N));x=N;p=[random.choice(PR) if random.random()<.5 else Fr(random.randint(1,49),50) for _ in range(N+1)]
    L=[i for i in C if ty[i]=='L'];R=[i for i in C if ty[i]=='R'];k=len(L)
    mN,mF=[random.choice([Fr(0),Fr(1,7),Fr(3),Fr(50)]) for _ in range(2)]
    def kappa(A):return sum((p[r] for r in A),Fr(0))
    def alpha(A):
        q=Fr(1)
        for r in A:q*=1-p[r]
        return 1-q
    before=[[r for r in R if r<l] for l in L];kap=[kappa(b) for b in before];al=[alpha(b) for b in before]
    M=[1/z for z in kap]+[Fr(0)];mu=[M[i]-M[i+1] for i in range(k)]
    assert all(z>=0 for z in mu)
    for i in range(k):assert kap[i]*(1-al[i])<=al[i]<=kap[i]        # Lemma 1(i)
    H={}
    for i in range(k):
        for j in range(i+1,k):
            g=alpha([r for r in R if L[i]<r<L[j]]);H[i,j]=g*M[i]-al[j]*(M[i]-M[j]);assert H[i,j]>=0   # Lemma 2
    w=lambda i,j,S: p[L[i]]*p[L[j]]*prod(S,i,j)
    def prod(S,i,j):
        q=Fr(1)
        for a in range(i+1,j):q*=1-p[L[a]]
        return q
    tau=[C+[x]]+[L[:m]+[c for c in C if c not in L[:m]]+[x] for m in range(1,k+1)];t1=[x]+C;ids=C+[x]
    case=random.choice([1,2,3]) if k else random.choice([1,3])
    if case==1: far={i:(1 if ty[i]=='R' and random.random()<.7 else 0) for i in C};far[x]=0
    if case==2: h=random.randrange(k);far={i:0 for i in ids}; far.update({L[j]:1 for j in range(h,k)})
    if case==3: far={i:(1 if ty[i]=='R' else 0) for i in C};far[x]=1
    def tup(order):
        def f(act):
            Di,D,U,F=stats(order,far,act);return [Fr(sum(Di.values())),Fr(D),Fr(U),Fr(F),K_direct(order,far,act,mN,mF),Fr(sum(far[i] for i in Di)),Fr(len(Di))]
        return f
    a0=avg(tup(tau[0]),ids,p);am=[avg(tup(t),ids,p) for t in tau[1:]]
    for a in [a0]+am: assert a[4]==2*(mF/2+a[5]/2+a[0]+mF*a[1]+mN*a[2])      # formula (3)
    ST=sum((m*(a0[0]-a[0]) for m,a in zip(mu,am)),Fr(0));SD=sum((m*(a0[1]-a[1]) for m,a in zip(mu,am)),Fr(0));SU=sum((m*(a0[2]-a[2]) for m,a in zip(mu,am)),Fr(0))
    p1=p[:];p1[x]=Fr(1);b0=avg(tup(tau[0]),ids,p1);b1=avg(tup(t1),ids,p1);u=(b1[4]-b0[4])/2
    aC=avg(tup(C),C,p)   # C alone: T',D,U,F
    Lam=ST+mF*SD+mN*SU-u
    phi=[];q=Fr(1)
    for l in L:phi.append(q*p[l]);q*=1-p[l]
    if case in(1,2): assert u==-aC[2]-mF*aC[3]                                  # (5)
    if case==1:
        assert ST>=0 and SD>=0 and SU>=0 and Lam>=aC[2]
        assert aC[2]>=alpha([r for r in R if far[r]])
    if case==2:
        assert SU==sum((w(i,j,0)*H[i,j] for i in range(h,k) for j in range(i+1,k)),Fr(0))
        some=1-__import__('math').prod([1-p[L[j]] for j in range(h,k)])
        assert ST>=-some and aC[2]>=some and SD+aC[3]>=0 and Lam>=0
    if case==3:
        fL=[ph*(1-a) for ph,a in zip(phi,al)];PfL=sum(fL,Fr(0))
        def ff(act):
            A=[i for i in C if act[i]];return [Fr(len(A)) if A and ty[A[0]]=='L' else Fr(0),Fr(1 if A and ty[A[0]]=='L' else 0),Fr(1 if A and ty[A[-1]]=='L' else 0)]
        e=avg(ff,C,p);assert e[1]==PfL
        assert u==e[0]-aC[1]+mF*e[1]+mN*(e[1]-e[2])                              # (9)
        ex=p[x]*sum((a*b*c for a,b,c in zip(phi,al,M)),Fr(0))
        assert ST>=e[0]+ex and SD>=e[1] and SU>=e[1]-e[2] and Lam>=ex
    cnt[case-1]+=1
print('cuts checked: right of x',cnt[0],', beyond the root',cnt[1],', between root and x',cnt[2],'- all statements hold')
