"""Program 1. Works straight from bundles and bids, by the definitions in arXiv:1209.2131:
 all feasible coalitions, efficient W, Vickrey prices by formula (2), coalition core constraints
 sum_{W\\C} p >= sum_{C\\W} b, then checks a CLAIMED price vector through the KKT conditions of the paper
 (and, for the minimum-revenue variant, through an explicit LP-dual certificate). Exact fractions."""
from fractions import Fraction as F
def coalitions(bundles):
    out=[]
    def rec(i,used,cur):
        if i==len(bundles): out.append(frozenset(cur)); return
        rec(i+1,used,cur)
        if not used & bundles[i]: rec(i+1,used|bundles[i],cur+[i])
    rec(0,frozenset(),[]); return out
def setup(bundles,bids,W):
    T=coalitions(bundles); val={C:sum((bids[i] for i in C),F(0)) for C in T}
    best=max(val.values()); assert val[W]==best and sum(v==best for v in val.values())==1,"W not the unique optimum"
    v={j:max(val[C] for C in T if j not in C)-(best-bids[j]) for j in W}
    cons={}
    for C in T:
        S=W-C; r=sum((bids[i] for i in C-W),F(0))
        cons[S]=max(cons.get(S,F(0)),r)
    return v,cons,len(T)
def check(bundles,bids,W,p,lam,mu,mrc=None):
    v,cons,nT=setup(bundles,bids,W)
    assert all(sum((p[j] for j in S),F(0))>=r for S,r in cons.items()),"core violated"
    assert all(p[j]<=bids[j] for j in W)
    rho=F(0)
    if mrc:   # dual certificate that revenue is minimal: 1_W = sum y_S 1_S, y>=0, S tight at p
        y=mrc['y']; assert all(a>=0 for a in y.values())
        assert all(sum((a for S,a in y.items() if j in S),F(0))==1 for j in W)
        assert sum((a*cons[S] for S,a in y.items()),F(0))==sum(p.values())
        rho=mrc['rho']; assert rho>=0   # multiplier of  revenue <= minimum
    for S,l in lam.items(): assert l>=0 and (l==0 or sum((p[j] for j in S),F(0))==cons[S])
    for j,m in mu.items(): assert m>=0 and (m==0 or p[j]==bids[j])
    for j in W:
        assert p[j]==v[j]+sum((l for S,l in lam.items() if j in S),F(0))-mu.get(j,F(0))-rho,("stationarity",j)
    return v,nT,len(cons)
fs=frozenset
def windows(n,k): return [fs((i+t)%n+1 for t in range(k)) for i in range(n)]
def core_ex(n,k,B,K,b0,sets=None):
    """winner 0: item 0, bid b0; winners 1..n: own item, bid B; losers {0,j} bid B, {0}+S bid K"""
    b0=F(b0);B=F(B);K=F(K); sets=sets or windows(n,k); mult=sum(1 in S for S in sets); m=len(sets)
    assert all(sum(j in S for S in sets)==mult for j in range(1,n+1)) and m*k==n*mult
    bundles=[fs([j]) for j in range(n+1)]+[fs([0,j]) for j in range(1,n+1)]+[fs([0])|S for S in sets]
    bids=[b0]+[B]*n+[B]*n+[K]*m; W=fs(range(n+1))
    L=n*(k*b0-k*B+K)/(n+k*k)           # claimed payment of winner 0
    p={0:L}; p.update({j:B-b0+L*k/n for j in range(1,n+1)})
    v,nT,nc=check(bundles,bids,W,p,{fs([0])|S:L/m for S in sets},{})
    return p,v,nT,nc,len(bundles)-n-1
def report(name,f,lo,hi,steps=8):
    pts=[F(lo)+(F(hi)-F(lo))*i/steps for i in range(steps+1)]
    P=[f(b)[0][0] for b in pts]
    r={(P[i+1]-P[i])/(pts[i+1]-pts[i]) for i in range(steps)}
    x=f(pts[-1]); print(name,"b0:",lo,"->",hi," p0:",str(P[0]),"->",str(P[-1])," slope",*map(str,r),"| p at top",{j:str(a) for j,a in x[0].items()},"| Vickrey",{j:str(a) for j,a in x[1].items()},"| losers",x[4],"coalitions",x[2])
if __name__=="__main__":
    two=[fs([1,2,3]),fs([4,5,6])]
    report("A  7 winners",lambda b:core_ex(6,3,4,8,b,two),3,4)
    report("B  6 winners",lambda b:core_ex(5,2,4,6,b),3,4)
    three=[fs([1,2,3]),fs([4,5,6]),fs([7,8,9])]
    report("C 10 winners",lambda b:core_ex(9,3,12,21,b,three),10,12,2)
    # minimum-revenue variant, 10 winners: D=1..6 in pairs, E=7,8,9
    pairs=[fs([1,2]),fs([3,4]),fs([5,6])]; D=fs(range(1,7)); E_=fs([7,8,9])
    def mrc(b0):
        b0=F(b0)
        A=[fs([0])|(D-P) for P in pairs]; C=[P|E_ for P in pairs]
        bundles=[fs([j]) for j in range(10)]+[fs([0,j]) for j in range(1,7)]+A+C
        bids=[b0]+[F(8)]*6+[F(4)]*3+[F(8)]*6+[F(26)]*3+[F(19)]*3; W=fs(range(10))
        x0=2+(8-b0)/35; xg=(b0+6-x0)/4; xe=(9-2*xg)/3
        p={0:b0-x0}; p.update({g:8-xg for g in range(1,7)}); p.update({e:4-xe for e in E_})
        al=(b0-x0)/3; ka=(4-xe)/3; c=F(100)
        lam={S:al+c/3 for S in A}; lam.update({S:ka+c/3 for S in C})
        y={S:F(1,3) for S in A+C}
        v,nT,nc=check(bundles,bids,W,p,lam,{},dict(y=y,rho=c))
        return p,v,nT,nc,12
    report("E MRC 10 winners",mrc,5,8,3)
