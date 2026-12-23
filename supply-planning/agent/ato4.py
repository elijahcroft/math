# best LBLR cost (given lattice vectors) by best-first branching over MDPs with restricted actions
import numpy as np, itertools, heapq
class M:
    def __init__(s,A,q,h,c,mu,lam,X):
        A=np.array(A); s.A=A; m,n=A.shape; s.m,s.n=m,n; s.q,s.h,s.c,s.mu,s.lam,s.X=q,h,c,mu,lam,X
        s.S=list(itertools.product(*[range(X[i]+1) for i in range(m)])); s.N=len(s.S); s.idx={t:k for k,t in enumerate(s.S)}
        s.up=np.full((m,s.N),-1); s.dn=np.full((n,s.N),-1)
        for k,t in enumerate(s.S):
            for i in range(m):
                u=list(t); u[i]+=q[i]; s.up[i,k]=s.idx.get(tuple(u),-1)
            for j in range(n):
                s.dn[j,k]=s.idx.get(tuple(t[i]-int(A[i,j]) for i in range(m)),-1)
        s.hold=np.array([sum(h[i]*t[i] for i in range(m)) for t in s.S],float); s.to=np.vstack([s.up,s.dn])
        s.rate=np.array(list(mu)+list(lam)); s.pen=np.array([0.]*m+[lam[j]*c[j] for j in range(n)]); s.cc=np.array([0.]*m+list(c))
    def solve(s,no,yes,alpha=1e-8):
        # no/yes: sets of (event e, state k); returns act matrix, V, g, D=V(to)-V-c
        E=s.m+s.n; N=s.N; feas=s.to>=0; I=np.arange(N)
        can=feas.copy(); must=np.zeros_like(feas)
        for e,k in no: can[e,k]=False
        for e,k in yes:
            must[e,k]=True
        act=can.copy()
        for it in range(100):
            Q=np.zeros((N,N)); r=s.hold.copy()
            for e in range(E):
                K=I[act[e]]; Q[K,K]+=s.rate[e]; Q[K,s.to[e,K]]-=s.rate[e]; r[~act[e]]+=s.pen[e]
            Q[I,I]+=alpha; V=np.linalg.solve(Q,r)
            D=np.full((E,N),np.inf)
            for e in range(E):
                K=I[feas[e]]; D[e,K]=V[s.to[e,K]]-V[K]-s.cc[e]
            new=np.where(np.abs(D)<1e-6,act,D<0)&can|must
            if (new==act).all(): break
            act=new
        return act,V,alpha*V[0],D
    def rec(s,act):
        E,N=act.shape
        def reach(k):
            seen={k}; st=[k]
            while st:
                u=st.pop()
                for e in range(E):
                    if act[e,u]:
                        w=s.to[e,u]
                        if w not in seen: seen.add(w); st.append(w)
            return seen
        R=reach(0)
        while True:
            for u in list(R):
                r2=reach(u)
                if len(r2)<len(R): R=r2; break
            else: return R
    def conflicts(s,act,R,Ds):
        out=[]
        for e,Dv in enumerate(Ds):
            if not any(Dv): continue
            for k in R:
                hi = (act[e,k] if e>=s.m else not act[e,k])  # fulfil at x / not produce at x
                if not hi: continue
                t=s.S[k]
                while True:
                    t=tuple(a+b for a,b in zip(t,Dv)); y=s.idx.get(t)
                    if y is None: break
                    if y in R and (act[e,y]!=act[e,k]): out.append((e,k,y))
        return out
    def deltas(s):
        A=s.A
        D=[tuple(int(A[k].max()) if k==i else int(A[k].min()) for k in range(s.m)) for i in range(s.m)]
        for j in range(s.n):
            js=max([k for k in range(s.n) if k!=j],key=lambda k:s.c[k]); D.append(tuple(int(v) for v in A[:,js]))
        return D
    def best(s,Ds,maxn=3000):
        cnt=itertools.count(); a,V,g,D=s.solve(set(),set()); heap=[(g,next(cnt),frozenset(),frozenset(),a)]; g0=g; seen=0
        while heap:
            g,_,no,yes,a=heapq.heappop(heap); seen+=1
            if seen>maxn: return g0,g,a,'LB only'
            R=s.rec(a); C=s.conflicts(a,R,Ds)
            if not C: return g0,g,a,'exact'
            e,x,y=C[0]
            # fulfil(x) & not fulfil(y): branch no at x / yes at y.  not produce(x) & produce(y): branch yes at x / no at y
            if e>=s.m: br=[(no|{(e,x)},yes),(no,yes|{(e,y)})]
            else: br=[(no,yes|{(e,x)}),(no|{(e,y)},yes)]
            for no2,yes2 in br:
                if no2&yes2: continue
                if any(s.to[z[0],z[1]]<0 for z in yes2): continue
                a2,V2,g2,D2=s.solve(no2,yes2); heapq.heappush(heap,(g2,next(cnt),no2,yes2,a2))
        return g0,None,None,'none'
if __name__=="__main__":
    ex=[ ([[1,2,1]],[2],[10.],[5.,80.,100.],[.5],[.1,.2,.1],[30]),
         ([[1,2,3]],[3],[10.],[5.,200.,20.],[2.],[.1,.1,2.],[30]),
         ([[3,1,2]],[3],[10.],[40.,5.,200.],[1.],[1.,.2,.1],[30]),
         ([[2,1,1]],[2],[5.],[20.,5.,40.],[1.],[1.,.1,.1],[30]),
         ([[3,2,1],[1,1,1]],[3,3],[10.,2.],[20.,5.,80.],[5.,5.],[2.,.2,.2],[12,12]),
         ([[2,1],[5,2]],[2,3],[1.,10.],[5.,20.],[.2,5.],[1.,2.],[14,14])]
    for A,q,h,c,mu,lam,X in ex:
        p=M(A,q,h,c,mu,lam,X); Ds=p.deltas(); g0,g,a,st=p.best(Ds); print(A,q,h,c,mu,lam,'Delta',Ds,'opt %.6f LBLR %.6f gap %.3f%%'%(g0,g,100*(g/g0-1)),st)
