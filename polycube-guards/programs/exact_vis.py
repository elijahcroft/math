"""Exact test: does cube A of polycube P see the point p?  (closed visibility: segment must not meet the exterior)
p must have no integer coordinate. If A sees p, it does so from a point on a face of A facing p, and then from a
vertex of the line arrangement cut in that face by the planes through p and the axis-parallel grid lines.
So finitely many rational candidates decide the question exactly."""
from fractions import Fraction as Fr
import itertools, json, sys
def free_segment(p,a,empt):
    d=[a[i]-p[i] for i in range(3)]
    for E in empt:
        lo,hi=Fr(-1),Fr(2)
        ok=True
        for i in range(3):
            if d[i]==0:
                if not(E[i]<p[i]<E[i]+1): ok=False;break
            else:
                t1=(E[i]-p[i])/d[i];t2=(E[i]+1-p[i])/d[i]
                if t1>t2:t1,t2=t2,t1
                if t1>lo:lo=t1
                if t2<hi:hi=t2
                if lo>=hi: ok=False;break
        if ok and lo<hi and lo<1 and hi>0: return False
    return True
class Poly:
    def __init__(s,cells):
        s.c=[tuple(c) for c in cells];s.set=set(s.c)
        s.lo=[min(c[i] for c in s.c) for i in range(3)];s.hi=[max(c[i] for c in s.c)+1 for i in range(3)]
        s.emp=[e for e in itertools.product(*[range(s.lo[i],s.hi[i]) for i in range(3)]) if e not in s.set]
    def sees(s,A,p):
        """returns a rational point of A that sees p, or None"""
        if all(A[i]<p[i]<A[i]+1 for i in range(3)): return p
        # only empties in the bounding box of A and p matter
        l=[min(A[i],p[i]) for i in range(3)];h=[max(A[i]+1,p[i]) for i in range(3)]
        emp=[e for e in s.emp if all(e[i]<h[i] and e[i]+1>l[i] for i in range(3))]
        for ax in range(3):
            if A[ax]<p[ax]<A[ax]+1: continue
            k=A[ax] if p[ax]<A[ax] else A[ax]+1
            u,v=[i for i in range(3) if i!=ax]
            G=lambda i:range(s.lo[i],s.hi[i]+1)
            us={Fr(A[u]),Fr(A[u]+1)};vs={Fr(A[v]),Fr(A[v]+1)}
            for i in G(ax):
                r=(k-p[ax])/(i-p[ax])
                if r<0: continue
                for j in G(u):
                    y=p[u]+(j-p[u])*r
                    if A[u]<=y<=A[u]+1: us.add(y)
                for j in G(v):
                    y=p[v]+(j-p[v])*r
                    if A[v]<=y<=A[v]+1: vs.add(y)
            cand=set(itertools.product(us,vs))
            if A[u]<=p[u]<=A[u]+1 and A[v]<=p[v]<=A[v]+1: cand.add((p[u],p[v]))
            for i in G(u):
                for j in G(v):
                    sl=(j-p[v])/(i-p[u])
                    for y in us:
                        z=p[v]+sl*(y-p[u])
                        if A[v]<=z<=A[v]+1: cand.add((y,z))
                    for z in vs:
                        y=p[u]+(z-p[v])/sl
                        if A[u]<=y<=A[u]+1: cand.add((y,z))
            for y,z in cand:
                a=[None]*3;a[ax]=Fr(k);a[u]=y;a[v]=z
                if free_segment(p,a,emp): return tuple(a)
        return None
def min_guards_lb(cells,pts_per=None,verbose=False):
    """hitting-set lower bound from sample points: returns (lb, points, masks)"""
    P=Poly(cells);n=len(P.c)
    # leaves of the face graph are the critical cubes
    D=[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
    off=pts_per or [Fr(1,17),Fr(16,17)]
    pts=[];mk=[]
    for c in P.c:
        deg=sum(tuple(c[i]+d[i] for i in range(3)) in P.set for d in D)
        if deg!=1: continue
        for o in itertools.product(off,repeat=3):
            p=tuple(c[i]+o[i]+Fr(1,1009*(i+2)) for i in range(3))
            m=0
            for j,A in enumerate(P.c):
                if P.sees(A,p) is not None: m|=1<<j
            pts.append(p);mk.append(m)
    return P,pts,mk
def hit(masks,k):
    if not masks: return True
    if k==0: return False
    m=min(masks,key=lambda x:bin(x).count('1'));j=0
    while m>>j:
        if m>>j&1 and hit([x for x in masks if not x>>j&1],k-1): return True
        j+=1
    return False
if __name__=='__main__':
    import time
    f=sys.argv[1];g=int(sys.argv[2]);i0=int(sys.argv[3]);t=time.time()
    L=json.load(open(f));yes=0;no=[]
    i=i0
    while i<len(L) and time.time()-t<70:
        P,pts,mk=min_guards_lb(L[i])
        if not hit(mk,g-1): yes+=1
        else: no.append(i)
        i+=1
    print(f,'g',g,'range',i0,i,'of',len(L),'certified to need g:',yes,'not certified:',len(no),no[:40],round(time.time()-t,1))
