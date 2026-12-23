# own checks for the second round of queueing results (exact fractions unless said otherwise)
import random,time
from fractions import Fraction as F
rnd=random.Random(11)
def solve(M):
    m=len(M)
    for c in range(m):
        k=next(k for k in range(c,m) if M[k][c]!=0); M[c],M[k]=M[k],M[c]; v=M[c][c]; M[c]=[x/v for x in M[c]]
        for k in range(m):
            if k!=c and M[k][c]!=0: w=M[k][c]; M[k]=[x-w*y for x,y in zip(M[k],M[c])]
    return [r[m] for r in M]
def queue(branches,c,n):
    """arrival gaps: branch (prob, rate, stages) = Erlang; exponential service rate 1, c servers, at most n in system.
    continuous-time chain on (number, branch, stage). returns p(n) = share admitted, L/lambda = p(n) w(n)"""
    ph=[(b,s) for b,(pr,ra,st) in enumerate(branches) for s in range(st)]; S=[(k,x) for k in range(n+1) for x in ph]; ix={s:i for i,s in enumerate(S)}
    m=len(S); M=[[F(0)]*(m+1) for _ in range(m)]
    def add(a,b,w): M[ix[b]][ix[a]]+=w; M[ix[a]][ix[a]]-=w
    for (k,(b,s)) in S:
        pr,ra,st=branches[b]
        if k: add((k,(b,s)),(k-1,(b,s)),F(min(k,c)))
        if s+1<st: add((k,(b,s)),(k,(b,s+1)),ra)
        else:
            for b2,(p2,_,_) in enumerate(branches): add((k,(b,s)),(min(k+1,n),(b2,0)),ra*p2)
    M[0]=[F(1)]*m+[F(1)]; pi=solve(M); lam=adm=F(0); L=F(0)
    for (k,(b,s)),i in ix.items():
        L+=k*pi[i]
        if s+1==branches[b][2]: lam+=branches[b][1]*pi[i]; adm+=branches[b][1]*pi[i]*(k<n)
    return adm/lam,L/lam
print("== Simonovits II")
for R,sc,us in ((F(31,10),((F(9,10),100),(F(1,10),1)),(F(1,25),F(1,4))),(F(32,5),((F(99,100),10000),(F(1,100),1)),(F(1,1000),F(1,16)))):
    for u in us:
        g=[(lambda q:q[0]*R-q[1])(queue([(p,k*u,1) for p,k in sc],1,n)) for n in range(1,8)]; print(" reward",R,"u",u,"gain per arrival",[str(x) for x in g[:2]],[round(float(x),5) for x in g],"best limit",g.index(max(g))+1)
print("== Simonovits I: random systems"); t0=time.time(); N=bad1=bad2=strict=0
while time.time()-t0<45:
    c=rnd.randint(1,3); k=rnd.randint(1,2); w=[rnd.randint(1,9) for _ in range(k)]; br=[(F(x,sum(w)),F(rnd.randint(1,40),rnd.randint(1,10)),rnd.randint(1,3)) for x in w]
    top=c+4; q=[(F(0),F(0))]+[queue(br,c,n) for n in range(1,top+1)]; mm=[None]+[(q[n][1]-q[n-1][1])/(q[n][0]-q[n-1][0]) for n in range(1,top+1)]
    W=lambda i: F(1) if i<c else F(i+1,c)
    bad1+=any(mm[n]!=1 for n in range(1,c+1)) or any(mm[n+1]-mm[n]<=F(1,c) for n in range(c,top))
    R=F(rnd.randint(11,60),10)
    if W(top-1)<=R: continue
    # best toll for the collector; brute force: all candidate tolls, customers choose for themselves
    def pick_ind(t): return max([n for n in range(1,top+1) if W(n-1)<=R-t],default=0)
    def pick_grp(t):
        v=[q[n][0]*(R-t)-q[n][1] for n in range(top+1)]; return max(n for n in range(top+1) if v[n]==max(v))
    cand=[R-W(n-1) for n in range(1,top+1)]+[R-mm[n] for n in range(1,top+1)]; cand=[t for t in cand if t>=0]
    if not cand: continue
    ind=max((q[pick_ind(t)][0]*t,-pick_ind(t)) for t in cand); grp=max((q[pick_grp(t)][0]*t,pick_grp(t)) for t in cand); N+=1
    bad2+=grp[1]>-ind[1]; strict+=grp[1]<-ind[1]
print(" games",N,"marginal step wrong",bad1,"organised limit larger",bad2,"strictly smaller",strict)
print("== Haviv-Ravner: closed form against the usual recursion, exact"); bad=0
for _ in range(1500):
    n=rnd.randint(1,6); b=sorted({F(rnd.randint(1,60),rnd.randint(1,7)) for _ in range(n)}); n=len(b); w=[rnd.randint(1,9) for _ in b]; tot=F(rnd.randint(1,19),20); r=[tot*x/sum(w) for x in w]; al=1-tot
    Lf=lambda t: 1-sum(rk*(1-t/bk) for rk,bk in zip(r,b) if bk>t)
    Wc=[]
    for a in b: Wc.append((1/al-sum(r[k]*Wc[k]*(1-b[k]/a) for k in range(n) if b[k]<a))/Lf(a))
    a=F(rnd.randint(1,80),rnd.randint(1,7)); direct=(1/al-sum(r[k]*Wc[k]*(1-b[k]/a) for k in range(n) if b[k]<a))/Lf(a)
    pts=[F(0)]+[x for x in b if x<a]+[a]; integ=sum((y-x)/(Lf(x)*Lf(y)) for x,y in zip(pts,pts[1:])); bad+= integ/a!=direct
print(" mismatches",bad)
print("== Haviv-Ravner: shoot from every first slope (floating point), count end points that fit")
def shoot(s,r,m):
    al=1-sum(r); t=0.; L=al; I=0.; bs=[]   # M(t)=I/t^2, I=int 2u L'/L^3
    for ri,mi in zip(r,m):
        def Mval(x):
            d=(x-t); L2=L+s*d; a=L-s*t      # L(u)=a+s u ; int 2 s u/(a+s u)^3 du = [-(2/s)(1/L) + a/(s L^2)]
            G=lambda l:(-2/l+a/(l*l))/s
            return (I+G(L2)-G(L))/(x*x),L2,I+G(L2)-G(L)
        lo=t if t>0 else 1e-12; hi=max(1.,2*lo)
        if Mval(lo*(1+1e-12))[0]<mi: return None
        while Mval(hi)[0]>mi:
            hi*=2
            if hi>1e9: return None
        for _ in range(80):
            mid=(lo+hi)/2
            if Mval(mid)[0]>mi: lo=mid
            else: hi=mid
        _,L2,I=Mval(lo); t=lo; L=L2; bs.append(lo); s-=ri/lo
        if s<=0: return (L-1 if len(bs)==len(r) else 9.),bs
    return 9.,bs
games=multi=0
for _ in range(300):
    n=rnd.randint(2,5); w=[rnd.random()+.02 for _ in range(n)]; tot=rnd.uniform(.05,.97); r=[tot*x/sum(w) for x in w]; m=sorted([10**rnd.uniform(-2,2) for _ in range(n)],reverse=True); al=1-tot
    sig=[]
    for k in range(700):
        s=10**(-4+k*.012); x=[]; tt=s; res=shoot(s,r,m)
        if res is None: continue
        # equilibrium iff the slope after the last class is exactly 0; sign of the remaining slope
        rest=s-sum(a/b for a,b in zip(r,res[1])) if len(res[1])==n else -1.; sig.append(rest>0)
    ch=sum(a!=b for a,b in zip(sig,sig[1:])); games+=1; multi+=ch!=1
print(" games",games,"with a number of solutions other than one:",multi)
print("== Wu-Bui-Johari, one class: criterion against a grid search (floating point)"); dis=0
for _ in range(3000):
    rho=rnd.uniform(.02,.98); a=rnd.uniform(.02,.99); cr=(1-rho)/(2-rho)
    if abs(a-cr)<.01: continue
    V=lambda t:(t*(1-rho)+1)/((1-rho)*(1-rho+t)); P=rho/((1-rho)*(2-rho))/a; c1=V(1)+P; best=min(V(t)+P*t**a for t in [10**(-60+k*.25) for k in range(272)]); dis+= (best<c1-1e-9)!=(a<cr)
print(" disagreements",dis)
