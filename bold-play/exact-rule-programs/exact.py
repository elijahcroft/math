# Second program, exact fractions, written straight from the definition of the game (does not use C).
# V enclosure = win chance of the bold process after N rounds, plus chance still alive.
from fractions import Fraction as F
import random, sys, time
def bold(g,r,A,w,N=60):
    lo=F(0);c=F(1)
    for _ in range(N):
        if g>=1: return lo+c,lo+c
        if g<=0: return lo,lo
        s=min(g,(A-g)/r); up=(g+r*s)/A; dn=(g-s)/A
        if up>=1: lo+=c*w;c*=1-w;g=dn
        else: assert dn==0; c*=w;g=up
    if g>=1: return lo+c,lo+c
    if g<=0: return lo,lo
    return lo,lo+c
def jumps(r,A,w,depth,cap=400):
    # fortunes from which bold play is finished (0 or 1) after finitely many rounds: g -> preimages of 0.. under the bold map
    p=A/(1+r); pts={F(1):F(1)}; layer={F(1):F(1),F(0):F(0)}
    for _ in range(depth):
        new={}
        for g,v in layer.items():
            if g>0: new[p*g]=w*v
            x=p*(1+r*g)
            if x<1: new[x]=w+(1-w)*v
        for g in list(new):
            if g in pts: del new[g]
        pts.update(new); layer=new
        if len(pts)>cap: break
    return pts
def excess(r,a,w,cap=150,pairs=4000,N=60,rng=random):
    A=1+a;pts=jumps(r,A,w,40,cap);L=sorted(pts.items());viol=und=ok=eq=0;worst=None
    allp=[(i,j) for i in range(len(L)) for j in range(-1,i)]
    if len(allp)>pairs: allp=rng.sample(allp,pairs)
    for i,j in allp:
        t1,v1=L[i]; t2,v2=(F(0),F(0)) if j<0 else L[j]
        f=A*(t1+r*t2)/(1+r)
        if f>=1: continue
        s=(A*t1-f)/r; assert 0<=s<=f and (f-s)/A==t2 and (f+r*s)/A==t1
        d=w*v1+(1-w)*v2; lo,hi=bold(f,r,A,w,N)
        if hi<d: viol+=1; worst=(f,s,d,hi)
        elif lo>d: ok+=1
        elif lo==hi==d: eq+=1
        else: und+=1
    return viol,ok,eq,und,worst
if __name__=="__main__":
    rng=random.Random(int(sys.argv[1]) if len(sys.argv)>1 else 1); t0=time.time()
    tot={}
    while time.time()-t0<100:
        r=F(rng.randint(5,99),100); w0=1/(1+r)
        b=r*r+r-1; kind=rng.choice(['fair_ok','fair_bad','sub_ok_p>=r','sub_p<r'])
        if kind=='fair_ok':
            a=max(b,F(0))+(r-max(b,F(0)))*F(rng.randint(0,40),41); w=w0
        elif kind=='fair_bad':
            if b<=0: continue
            a=b*F(rng.randint(1,49),50); w=w0
        elif kind=='sub_ok_p>=r':
            a=max(b,F(0))+(r-max(b,F(0)))*F(rng.randint(0,40),41); w=w0*F(rng.randint(60,99),100)
        else:
            if b<=0 or w0<=F(1,2): continue
            a=b*F(rng.randint(1,49),50); w=F(1,2)+(w0-F(1,2))*F(rng.randint(1,19),20)
        if not 0<a<r: continue
        A=1+a;p=A/(1+r);q=1-w
        if p<r:
            h=(1-r)/(r*r); lo,hi=bold(h,r,A,w,200); thr=w*(2*w-1)/(q*q)
            pred = True if lo>=thr else (False if hi<thr else None)
        else: pred=True
        if w<=F(1,2): pred=True
        # denominators grow: keep plans short
        v,ok,eq,und,worst=excess(r,a,w,cap=60,pairs=500,N=40,rng=rng)
        k=(kind,pred); T=tot.setdefault(k,[0,0,0,0,0,0]); T[0]+=1; T[1]+=(v>0); T[2]+=v;T[3]+=ok;T[4]+=eq;T[5]+=und
        if v and pred: print("CONTRADICTION",r,a,w,worst)
    print("kind, predicted optimal: [parameter sets, sets with a violation, violations, strict ok, exact ties, undecided]")
    for k in tot: print(k,tot[k])
