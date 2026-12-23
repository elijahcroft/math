# Referee test 2: the statements of sections 2.5, 3, 4 of rep_a on single cuts (P empty, start 0, arbitrary tail S). Own code.
import random,sys,time
from fractions import Fraction as Fr
from itertools import product
from core import cost_pair
seed=int(sys.argv[1]); T=float(sys.argv[2]); rng=random.Random(seed); t0=time.time()
def rp():
    u=rng.random()
    return Fr(1) if u<.2 else Fr(rng.randint(1,9),10) if u<.5 else Fr(1,rng.randint(20,1000)) if u<.75 else Fr(rng.randint(990,999),1000)
def stats(row,far,act):
    """row: list of clients; returns U,D,Phi,dict D_z for active z"""
    side=0;U=D=0;Dz={};last=0
    for z in row:
        if not act[z]: continue
        f=far[z]
        if f!=side:
            if f: U+=1
            else: D+=1
            side=f
        Dz[z]=D; last=f
    return U,D,last,Dz
cnt=dict(inst=0,c1=0,c2=0,c3=0,k3=0,formula3=0)
while time.time()-t0<T:
    k=rng.choice([0,1,2,3,3,4,5]); nr=rng.randint(0,max(0,6-k)); ns=rng.randint(0,2)
    yb=Fr(rng.randint(1,6)); yx=Fr(rng.randint(0,int(yb))) if rng.random()<.8 else yb
    lefts=sorted([-Fr(rng.choice([0,1,1,2,3,5,9])) for _ in range(k)],reverse=True)
    rights=[yb+Fr(rng.choice([0,0,1,2,7])) for _ in range(nr)]
    seq=['l']*k+['r']*nr; rng.shuffle(seq)
    y=[yb]; typ=['b']; li=0;ri=0
    for s in seq:
        if s=='l': y.append(lefts[li]); li+=1; typ.append('l')
        else: y.append(rights[ri]); ri+=1; typ.append('r')
    nC=len(y); C=list(range(nC)); x=nC; y.append(yx); S=list(range(nC+1,nC+1+ns))
    for _ in S: y.append(Fr(rng.randint(-10,12)))
    n=len(y); p=[rp() for _ in range(n)]; cnt['inst']+=1; cnt['k3']+=k>=3
    ls=[c for c in C if typ[c]=='l']; R=[c for c in C if typ[c]!='l']
    kap=[sum(p[r] for r in C[:l] if typ[r]!='l') for l in ls]; M=[1/v for v in kap]+[Fr(0)]; mu=[M[m]-M[m+1] for m in range(k)]
    alpha=[]
    for l in ls:
        q=Fr(1)
        for r in C[:l]:
            if typ[r]!='l': q*=1-p[r]
        alpha.append(1-q)
    rows=[C+[x]]+[ls[:m]+[c for c in C if c not in ls[:m]]+[x] for m in range(1,k+1)]; rowp=[x]+C
    # tail weights c_j
    cj={}; z=Fr(1); rem=sum(p[s] for s in S)
    for s in S: rem-=p[s]; cj[s]=z*p[s]*(1+rem); z*=1-p[s]
    W=sum(p[s] for s in S)
    pts=sorted(set(y+[Fr(0)])); cuts=[(pts[i]+pts[i+1])/2 for i in range(len(pts)-1)]
    core=C+[x]; pats=[]
    for a in product((0,1),repeat=len(core)):
        pr=Fr(1)
        for c,ai in zip(core,a): pr*=p[c] if ai else 1-p[c]
        if pr: pats.append((dict(zip(core,a)),pr))
    for c in cuts:
        far={v:int((y[v]>c) if c>0 else (y[v]<c)) for v in range(n)}
        mF=sum(cj[s] for s in S if far[s]); mN=W-mF
        def E(row,cond=None):
            eT=eD=eU=ePhi=Fr(0); tot=Fr(0)
            for a,pr in pats:
                if cond and not cond(a): continue
                U,D,Ph,Dz=stats(row,far,a); eT+=pr*sum(Dz.values()); eD+=pr*D; eU+=pr*U; ePhi+=pr*Ph; tot+=pr
            return eT,eD,eU,ePhi,tot
        st=[E(r) for r in rows]
        # formula (3) against the direct cost on the two-point instance, tail included
        yc=[Fr(far[v]) for v in range(n)]
        Efar=sum(p[v]*far[v] for v in core)
        for r,s in zip(rows,st):
            Kdir=cost_pair(tuple(r+S),yc,p)
            # latency of S itself from its start is  const + V(end): remove the order-independent constant by comparing differences
            if r is rows[0]: K0=Kdir; f0=2*(s[0]+mF*s[1]+mN*s[2])
            assert Kdir-K0==2*(s[0]+mF*s[1]+mN*s[2])-f0,('formula3',y,p,c); cnt['formula3']+=1
        ST=sum(mu[m]*(st[0][0]-st[m+1][0]) for m in range(k)); SD=sum(mu[m]*(st[0][1]-st[m+1][1]) for m in range(k)); SU=sum(mu[m]*(st[0][2]-st[m+1][2]) for m in range(k))
        xa=lambda a:a[x]==1
        a0=E(rows[0],xa); a1=E(rowp,xa); u=((a1[0]-a0[0])+mF*(a1[1]-a0[1])+mN*(a1[2]-a0[2]))/p[x]
        # direct u
        udir=(cost_pair(tuple(rowp+S),yc,p)-K0)/p[x]/2; assert u==udir,('u',y,p,c)
        Lam=ST+mF*SD+mN*SU-u
        # statistics of C alone
        def EC(fn):
            return sum(pr*fn(a,*stats(C,far,a)) for a,pr in pats if a[x]==0)/(1-p[x]) if p[x]<1 else sum(pr*fn(a,*stats(C,far,a)) for a,pr in pats)
        EUC=EC(lambda a,U,D,Ph,Dz:U); EPhC=EC(lambda a,U,D,Ph,Dz:Ph); EDC=EC(lambda a,U,D,Ph,Dz:D)
        def firstlast(a):
            actv=[v for v in C if a[v]]
            return (bool(actv) and typ[actv[0]]=='l', bool(actv) and typ[actv[-1]]=='l', len(actv))
        if c>yx:
            assert ST>=0 and SD>=0 and SU>=0 and u==-EUC-mF*EPhC,('case1',y,p,c)
            q=Fr(1)
            for r in R:
                if y[r]>c: q*=1-p[r]
            assert Lam>=EUC>=1-q,('case1 Lam',y,p,c); cnt['c1']+=1
        elif c<0:
            assert u==-EUC-mF*EPhC,('case2 u',y,p,c)
            pfar=1-(lambda q:q)(__import__('functools').reduce(lambda q,l:q*(1-p[l]) if far[l] else q,ls,Fr(1)))
            assert SU>=0 and SD+EPhC>=SU and ST>=-pfar and pfar<=EUC and Lam>=0,('case2',y,p,c,ST,SD,SU); cnt['c2']+=1
        else:
            PfL=EC(lambda a,U,D,Ph,Dz:int(firstlast(a)[0])); PlL=EC(lambda a,U,D,Ph,Dz:int(firstlast(a)[1])); EnfL=EC(lambda a,U,D,Ph,Dz:firstlast(a)[2] if firstlast(a)[0] else 0)
            assert u==EnfL-EDC+mF*PfL+mN*(PfL-PlL),('(9)',y,p,c)
            noneL=Fr(1); s2=Fr(0)
            for idx,l in enumerate(ls): s2+=noneL*p[l]*alpha[idx]/kap[idx]; noneL*=1-p[l]
            assert SD>=PfL and ST>=EnfL+p[x]*s2 and SU>=SD-PlL and Lam>=EDC+p[x]*s2>=0,('case3',y,p,c); cnt['c3']+=1
print('seed',seed,cnt,'all assertions passed')
