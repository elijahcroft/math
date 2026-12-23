"""Theorem 2 (any hypergraph T gives an auction with rate sum y+/(1+|y|^2)), the 21-winner example, and a random
 test of 'two losers are never enough' with winners who may want several items (losers may be compatible)."""
import itertools, random, time
from fractions import Fraction as Q
from verify2 import auction, mask, project, solve_lin
def indep(rows):
    out=[];red=[]
    for idx,r in enumerate(rows):
        v=[Q(t) for t in r]
        for p,u in red:
            if v[p]!=0: f=v[p]; v=[a-f*b for a,b in zip(v,u)]
        p=next((i for i,t in enumerate(v) if t!=0),None)
        if p is None: continue
        iv=1/v[p]; red.append((p,[t*iv for t in v])); out.append(idx)
    return out
def minnorm(T,n):
    rows=[[int(j+1 in S) for j in range(n)] for S in T]; I=indep(rows); R=[rows[i] for i in I]
    G=[[Q(sum(a*b for a,b in zip(r,s))) for s in R] for r in R]; mu=solve_lin(G,[Q(1)]*len(R))
    y=[sum(m*r[j] for m,r in zip(mu,R)) for j in range(n)]
    return y if all(sum(a*b for a,b in zip(r,y))==1 for r in rows) else None
def thm2(T,n,t=Q(1,10**6)):
    y=minnorm(T,n)
    if y is None: return None
    N=len(T); L=[sum(j in S for S in T) for j in range(1,n+1)]; X=N+1; xi=Q(1,2); b0=N+xi
    bids=[Q(X+L[j]+(1 if y[j]>0 else 0)) for j in range(n)]; b=[b0]+bids
    los=[(mask(0,j+1),b0+bids[j]-(X+L[j])) for j in range(n) if y[j]>0]
    los+=[(mask(0,*S),b0+sum(bids[j-1] for j in S)-(xi+len(S)*X)) for S in T]
    f=lambda z:auction([z]+bids,los)[0][0]; hi=f(b0); lo=f(b0-t); assert hi==N
    want=sum(a for a in y if a>0)/(1+sum(a*a for a in y)); assert (hi-lo)/t==want,(T,want,(hi-lo)/t); return want
random.seed(3); c=0; t0=time.time(); neg=0
while time.time()-t0<30:
    n=random.randint(3,8); T=list({tuple(sorted(random.sample(range(1,n+1),random.randint(2,min(n,4))))) for _ in range(random.randint(1,n))})
    r=thm2(T,n)
    if r is not None: c+=1; neg+=any(a<0 for a in minnorm(T,n))
print("Theorem 2 confirmed exactly on",c,"random hypergraphs,",neg,"of them with a negative y")
A=[1,2,3,4];B=[5,6,7,8];C=list(range(9,21))
allT=[tuple(B)]+[tuple(A+[b]) for b in B]+[tuple(sorted(set(A)-{a}))+(c,d) for a in A for c,d in itertools.combinations(C,2)]
rows=[[int(j+1 in S) for j in range(20)] for S in allT]; order=[0,1,2,3,4]+random.sample(range(5,len(allT)),len(allT)-5)
I=indep([rows[i] for i in order]); T=[allT[order[i]] for i in I]; print("21 winners: sets used",len(T)); r=thm2(T,20)
print("   rate",r,float(r)," max_k formula 20/9 =",20/9,"  y:",[str(t) for t in minnorm(T,20)][::4]); print("   T =",T)
# two losers, arbitrary constraint sets N1,N2, compatible or not
random.seed(8); best=Q(0); c=0; t0=time.time(); e=Q(1,10**6)
while time.time()-t0<35:
    w=random.randint(3,9); b=[Q(random.randint(1,12)) for _ in range(w)]
    if random.random()<.6: b=[b[0]]+[b[1]]*(w-1)
    N=[[j for j in range(w) if (j==0 and random.random()<.85) or (j and random.random()<.55)] for _ in range(2)]
    if not N[0] or not N[1]: continue
    comp=random.random()<.5; L=[Q(random.randint(0,int(sum(b[j] for j in S)))) for S in N]
    cons=[(set(N[0]),L[0]),(set(N[1]),L[1])]+([(set(N[0])|set(N[1]),L[0]+L[1])] if comp else [])
    def pay(b0):
        bb=[b0]+b[1:]; tot=lambda S:sum((bb[j] for j in S),Q(0))
        if any(r>tot(S) for S,r in cons): return None
        v=[max([Q(0)]+[r-tot(S-{j}) for S,r in cons if j in S]) for j in range(w)]
        rows=[([int(j in S) for j in range(w)],r) for S,r in cons]+[([int(i==j) for i in range(w)],Q(0)) for j in range(w)]+[([-int(i==j) for i in range(w)],-bb[j]) for j in range(w)]
        return project(v,rows)[0][0]
    hi=pay(b[0]); lo=pay(b[0]-e)
    if hi is None or lo is None: continue
    c+=1; g=(hi-lo)/e; best=max(best,g); assert g<=1
print("two losers:",c,"random auctions, largest rate",best)
