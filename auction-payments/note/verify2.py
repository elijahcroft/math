"""Program 2, separate from program 1: shares no code and is not told any answer.
 beta(S) (best value of losers usable when the winners S are thrown out) by recursion on bitmasks,
 Vickrey price v_j = max(0, max_{S has j} beta(S)-b(S-j)), and the projection computed by an exact
 dual active-set method (Goldfarb-Idnani) in fractions. mode 'mrc' projects v - M*1 (M large) and checks that
 the revenue is unchanged when M is doubled."""
from fractions import Fraction as Q
import random,sys,time
def solve_lin(G,h):
    n=len(h); A=[G[i][:]+[h[i]] for i in range(n)]
    for c in range(n):
        pr=next(r for r in range(c,n) if A[r][c]!=0); A[c],A[pr]=A[pr],A[c]
        iv=1/A[c][c]; A[c]=[a*iv for a in A[c]]
        for r in range(n):
            if r!=c and A[r][c]!=0:
                f=A[r][c]; A[r]=[x-f*y for x,y in zip(A[r],A[c])]
    return [A[i][n] for i in range(n)]
def project(d,rows):
    """nearest point to d subject to  a.x >= r  for (a,r) in rows"""
    n=len(d); x=d[:]; act=[]; u=[]
    dot=lambda a,b:sum((p*q for p,q in zip(a,b) if p and q),Q(0))
    while True:
        viol=[(dot(a,x)-r,i) for i,(a,r) in enumerate(rows) if i not in act]
        viol=[t for t in viol if t[0]<0]
        if not viol: return x,{i:t for i,t in zip(act,u)}
        _,p=min(viol); a,r=rows[p]; up=Q(0)
        while True:
            if act:
                G=[[dot(rows[i][0],rows[j][0]) for j in act] for i in act]
                rr=solve_lin(G,[dot(rows[i][0],a) for i in act])
                z=[a[k]-sum(rr[t]*rows[act[t]][0][k] for t in range(len(act))) for k in range(n)]
            else: rr=[]; z=[Q(t) for t in a]
            t1,l=min([(u[t]/rr[t],t) for t in range(len(act)) if rr[t]>0],default=(None,None))
            zz=dot(z,a); t2=(r-dot(a,x))/zz if zz!=0 else None
            if t1 is None and t2 is None: raise ValueError("infeasible")
            full = t1 is None or (t2 is not None and t2<=t1)
            t=t2 if full else t1
            if t2 is not None: x=[xi+t*zi for xi,zi in zip(x,z)]
            u=[ui-t*ri for ui,ri in zip(u,rr)]; up+=t
            if full: act.append(p); u.append(up); break
            act.pop(l); u.pop(l)
def auction(winbids,losers,mode='core'):
    """winner j wants item j; losers = list of (item mask, bid); items >= w are extra items"""
    w=len(winbids); full=(1<<w)-1
    beta={}
    def rec(i,used,val):
        S=used&full
        if val>beta.get(S,-1): beta[S]=val
        for t in range(i,len(losers)):
            m,b=losers[t]
            if not m&used: rec(t+1,used|m,val+b)
    rec(0,0,Q(0))
    bs=lambda S:sum((winbids[j] for j in range(w) if S>>j&1),Q(0))
    assert all(v<=bs(S) for S,v in beta.items()),"winners not efficient"
    v=[max([Q(0)]+[bt-bs(S&~(1<<j)) for S,bt in beta.items() if S>>j&1]) for j in range(w)]
    rows=[([S>>j&1 for j in range(w)],bt) for S,bt in beta.items() if S]
    rows+=[([int(i==j) for i in range(w)],Q(0)) for j in range(w)]
    rows+=[([-int(i==j) for i in range(w)],-winbids[j]) for j in range(w)]
    if mode=='core': return project(v,rows)[0],v
    M=Q(10**6); p=project([t-M for t in v],rows)[0]; p2=project([t-2*M for t in v],rows)[0]
    assert p==p2; return p,v
def mask(*a): return sum(1<<i for i in a)
def exA(b0,mode='core'):
    return auction([Q(b0)]+[Q(4)]*6,[(mask(0,j),Q(4)) for j in range(1,7)]+[(mask(0,1,2,3),Q(8)),(mask(0,4,5,6),Q(8))],mode)
def exB(b0,mode='core'):
    return auction([Q(b0)]+[Q(4)]*5,[(mask(0,j),Q(4)) for j in range(1,6)]+[(mask(0,j,j%5+1),Q(6)) for j in range(1,6)],mode)
def exC(b0,mode='core'):
    return auction([Q(b0)]+[Q(12)]*9,[(mask(0,j),Q(12)) for j in range(1,10)]+[(mask(0,j,j+1,j+2),Q(21)) for j in (1,4,7)],mode)
def exE(b0,mode='mrc'):
    P=[(1,2),(3,4),(5,6)]
    L=[(mask(0,j),Q(8)) for j in range(1,7)]
    for i in range(3):
        L.append((mask(0,*P[(i+1)%3],*P[(i+2)%3]),Q(26))); L.append((mask(*P[i],7,8,9),Q(19)))
    return auction([Q(b0)]+[Q(8)]*6+[Q(4)]*3,L,mode)
if __name__=="__main__":
    for nm,f,bs in (("A",exA,(3,Q(7,2),4)),("B",exB,(3,Q(7,2),4)),("C",exC,(10,11,12)),("E mrc",exE,(5,6,7,8))):
        r=[f(b) for b in bs]
        print(nm,"b0",*bs,"p0",*[str(x[0][0]) for x in r],"slopes",*[str((r[i+1][0][0]-r[i][0][0])/(bs[i+1]-bs[i])) for i in range(len(bs)-1)],"| v at bottom",*map(str,r[0][1]))
    # A over a whole range of bids
    prev=None
    for i in range(0,25):
        b=Q(i,4); p=exA(b)[0][0]; print(f"A b0={float(b):.2f} p0={float(p):.4f}"+("" if prev is None else f" slope {float((p-prev)*4):.3f}")); prev=p
