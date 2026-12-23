# exact test of the general theorem, cables k/N and 1/N, N=q k+rho.  grid: S=N(N-1)*2 steps so that cell ends j/N, points j/(N-1) and midpoints are grid points
from fractions import Fraction as F
import sys
def covs(N,k):
    S=2*N*(N-1); a=k*2*(N-1); b=2*(N-1); return S,a,b
def cov(S,a,b,x,u,p): return (x<=p<=x+a) or (u<=p<=u+b)
def test(N,k):
    q,r=divmod(N,k); S,a,b=covs(N,k); c=2*(N-1)  # cell length
    Sg=sum(N-i*k for i in range(1,q+1) if N-i*k>0)
    # --- upper bounds: every Defender placement (all grid + this is enough because only N points matter)
    pts=[2*N*j for j in range(N)]; cls=[[pts[j] for j in range(N) if j%k==s] for s in range(k)]
    mx1=mx2=mx3=mx4=0
    sm=set()
    for x in range(0,S+1):
        A=tuple(x<=p<=x+a for p in pts); sm.add(A)
    su=set(tuple(u<=p<=u+b for p in pts) for u in range(0,S+1))
    for A in sm:
        for B in su:
            C=[1 if s or t else 0 for s,t in zip(A,B)]
            n=[sum(C[s::k]) for s in range(k)]; pr=[m*(m-1)//2 for m in n]
            mx1=max(mx1,sum(C)); mx2=max(mx2,sum(pr))
            if r:
                mx3=max(mx3,sum(n[:r]))                   # large classes: <= rho+1
                for s in range(r): mx4=max(mx4,n[s]+sum(pr)-pr[s])  # <=2
    assert mx1<=k+1 and mx2<=1 and (r==0 or (mx3<=r+1 and mx4<=2))
    # --- lower bounds: explicit Defender mixtures, checked at every grid point (ends and midpoints of cells)
    v1=F(k+1,N) if r<=q else F(r+1,r*(q+1))
    strat={}
    def add(x,u,w): strat[(x*c,u*c)]=strat.get((x*c,u*c),0)+w
    if r<=q:   # tiling: q blocks then rho single cells
        for i in range(q):
            for s in range(q*k,N): add(i*k,s,F(1,q)*F(k+1,N))
            rest=1-F(r*(k+1),N); others=[t for t in range(q*k) if not i*k<=t<i*k+k]
            if rest:
                for t in others: add(i*k,t,F(1,q)*rest/len(others))
    else:
        for m in range(q+1):
            bl=[t*k for t in range(m)]+[t*k+r for t in range(m,q)]; gap=range(m*k,m*k+r)
            for x in bl:
                for s in gap: add(x,s,F(1,(q+1)*q*r))
    assert sum(strat.values())==1 and all(w>=0 for w in strat.values())
    m1=min(sum(w for (x,u),w in strat.items() if cov(S,a,b,x,u,p)) for p in range(S+1))
    assert m1==v1,(m1,v1)
    # pair strategy (paper Thm 3.2) in cells
    st=[]
    for t in range(1,q+1):
        for i in range(N-t*k):
            st.append(((t-1)*k*c,(t*k+i)*c)); st.append((S-t*k*c,S-(t*k+i+1)*c))
    assert len(st)==2*Sg
    P=range(1,S+1) if N<=9 else [c//2+c*j for j in range(N)]
    P=[0]+list(P)
    m2=2*Sg
    cv=[[p for p in range(len(P)) if cov(S,a,b,x,u,P[p])] for x,u in st]
    M=[[0]*len(P) for _ in P]
    for l in cv:
        for p in l:
            row=M[p]
            for z in l: row[z]+=1
    m2=min(min(r_) for r_ in M)
    assert m2>=2,(m2)
    v2=F(1,Sg)
    # --- contradiction
    if r:
        lhs=(q+1)*v1+(Sg-F(q*(q+1),2))*v2
        return q,r,v1,v2,lhs, lhs>2
    return q,r,v1,v2,None,None
for k in range(2,7):
    for N in range(2*k+1,min(2*k+9,20)):
        q,r,v1,v2,l,ok=test(N,k)
        if r: assert ok
        print(k,N,'q',q,'rho',r,'v1',v1,'v2',v2,'forced',l,'> 2:',ok,flush=True)
