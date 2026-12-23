# Exact check (Fractions) of the proof that the leximin mechanism allocates > half of the units.
import random,sys,time
from fractions import Fraction as Fr
from itertools import product
def feasible_sets(d,F,c):
    """dict: frozenset -> list of allocations (tuple agent->facility or -1)"""
    n=len(d); out={}
    def rec(i,free,al):
        if i==n:
            S=frozenset(j for j in range(n) if al[j]>=0)
            out.setdefault(S,[]).append(tuple(al)); return
        al.append(-1); rec(i+1,free,al); al.pop()
        for f in F[i]:
            if free[f]>=d[i]:
                free[f]-=d[i]; al.append(f); rec(i+1,free,al); al.pop(); free[f]+=d[i]
    rec(0,list(c),[]); return out
def simplex(A,b,obj):
    """max obj.x, A x = b (b>=0), x>=0; two-phase tableau with Bland's rule. returns x,duals y (y.A>=obj)."""
    m=len(A); n=len(A[0]); T=[[Fr(v) for v in A[i]]+[Fr(int(i==j)) for j in range(m)]+[Fr(b[i])] for i in range(m)]
    B=[n+i for i in range(m)]
    def run(cost,allowed):
        while True:
            z=[sum(cost[B[i]]*T[i][j] for i in range(m)) for j in range(n+m)]
            e=next((j for j in range(allowed) if j not in B and cost[j]-z[j]>0),None)
            if e is None: return z
            r=None
            for i in range(m):
                if T[i][e]>0:
                    q=T[i][-1]/T[i][e]
                    if r is None or q<r[0] or (q==r[0] and B[i]<B[r[1]]): r=(q,i)
            assert r is not None
            i=r[1]; p=T[i][e]; T[i]=[v/p for v in T[i]]
            for k in range(m):
                if k!=i and T[k][e]!=0:
                    g=T[k][e]; T[k]=[a-g*b_ for a,b_ in zip(T[k],T[i])]
            B[i]=e
    run([Fr(0)]*n+[Fr(-1)]*m,n)
    assert all(T[i][-1]==0 for i in range(m) if B[i]>=n)
    for i in range(m):          # drive artificials out where possible
        if B[i]>=n:
            e=next((j for j in range(n) if T[i][j]!=0 and j not in B),None)
            if e is not None:
                p=T[i][e]; T[i]=[v/p for v in T[i]]
                for k in range(m):
                    if k!=i and T[k][e]!=0:
                        g=T[k][e]; T[k]=[a-g*b_ for a,b_ in zip(T[k],T[i])]
                B[i]=e
    z=run([Fr(v) for v in obj]+[Fr(0)]*m,n)
    x=[Fr(0)]*(n+m)
    for i in range(m): x[B[i]]=T[i][-1]
    return x[:n],[z[n+i] for i in range(m)]
def leximin(n,allsets):
    M=[S for S in allsets if not any(S<R for R in allsets)]
    val={}
    while len(val)<n:
        act=[i for i in range(n) if i not in val]; K=len(M)
        A=[];b=[]
        for i in range(n):
            row=[int(i in S) for S in M]+[0 if i in val else -1]+[-int(i==j) for j in range(n)]
            A.append(row); b.append(val.get(i,Fr(0)))
        A.append([1]*K+[0]*(n+1)); b.append(1)
        x,y=simplex(A,b,[0]*K+[1]+[0]*n)
        t=x[K]; w=[-y[i] for i in range(n)]
        # certificate, checked independently of the solver
        assert all(v>=0 for v in w) and sum(w[i] for i in act)==1
        beta=max(sum((w[i] for i in S),Fr(0)) for S in allsets)
        assert t==beta-sum(w[i]*val[i] for i in val)
        for i in act:
            if w[i]>0: val[i]=t
    p={M[k]:x[k] for k in range(K) if x[k]>0}
    u=[sum((q for S,q in p.items() if i in S),Fr(0)) for i in range(n)]
    assert sum(p.values())==1 and all(u[i]==val[i] for i in range(n))
    return u,p
H=Fr(1,2)
def check(d,F,c,allA=True):
    n=len(d); m=len(c); sets=feasible_sets(d,F,c)
    u,p=leximin(n,sets)
    E=sum(d[i]*u[i] for i in range(n))
    D=max(sum(d[i] for i in S) for S in sets)
    assert E>=Fr(D+1,2),("THEOREM FAILS",d,F,c,E,D)
    P=frozenset(i for i in range(n) if u[i]<=H)
    for S in p:                                             # Step 1
        for i in P-S: assert (S&P)|{i} not in sets
    opt=[a for S in sets if sum(d[i] for i in S)==D for a in sets[S]]
    if not allA: opt=opt[:1]
    mm=0
    for A in opt[:20]:
        mm=max(mm,len(set(A)-{-1}))
        Z=[[i for i in P if A[i]==f] for f in range(m)]
        occ=[[] for f in range(m)]
        for S,q in p.items():                               # Step 2
            L=max(sets[S&P],key=lambda a:sum(1 for i in S&P if a[i]==A[i]))
            for f in range(m):
                o=sum(d[i] for i in S&P if L[i]==f); occ[f].append((q,o))
                for z in Z[f]:
                    if L[z]!=f: assert o>c[f]-d[z]
        for f in range(m):                                  # Step 3
            if Z[f]: assert sum(q*o for q,o in occ[f])>=Fr(1+sum(d[z] for z in Z[f]),2)
    return E,D,mm,len(P)
if __name__=="__main__":
    rng=random.Random(int(sys.argv[1])); T=float(sys.argv[2]); t0=time.time(); cnt=0; br=bg=None; mixed=0; nm=0
    while time.time()-t0<T:
        m=rng.randint(1,3); n=rng.randint(2,6); mc=rng.choice([1,2,3,5,8,20])
        c=[rng.randint(1,mc) for _ in range(m)]; d=[];F=[]
        for i in range(n):
            f0=rng.randrange(m); r=rng.random()
            d.append(rng.randint(1,c[f0]) if r<.4 else (c[f0]//2+1 if r<.7 else max(1,c[f0]//2) if r<.85 else c[f0]))
            F.append([f for f in range(m) if (f==f0 or rng.random()<.5) and c[f]>=d[-1]])
        E,D,mm,k=check(d,F,c); cnt+=1; mixed+=(0<k<n)
        if br is None or E/D<br[0]: br=(E/D,d,F,c)
        g=E-Fr(D+mm,2); nm+=(g<0)
        if bg is None or g<bg[0]: bg=(g,d,F,c)
    print("instances",cnt,"with both kinds of agents",mixed,"| smallest E/D",br[0],float(br[0]),br[1:],"| min E-(D+m)/2",bg,"neg:",nm)
