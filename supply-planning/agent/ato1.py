# ATO MDP (Nadar, Akan, Scheller-Wolf POM 2016): policy iteration; test Rule of Thumb 1 lattice structure on recurrent states
import numpy as np, itertools, sys
def solve(A,q,h,c,mu,lam,X,alpha=1e-7,maxit=200):
    A=np.array(A); m,n=A.shape
    shape=tuple(X[i]+1 for i in range(m)); S=list(itertools.product(*[range(s) for s in shape])); N=len(S)
    idx={s:k for k,s in enumerate(S)}
    up=np.full((m,N),-1); dn=np.full((n,N),-1)
    for k,s in enumerate(S):
        for i in range(m):
            t=list(s); t[i]+=q[i]
            if t[i]<=X[i]: up[i,k]=idx[tuple(t)]
        for j in range(n):
            t=tuple(s[i]-A[i,j] for i in range(m))
            if min(t)>=0: dn[j,k]=idx[t]
    hold=np.array([sum(h[i]*s[i] for i in range(m)) for s in S],float)
    prod=up>=0; ful=dn>=0
    I=np.arange(N)
    for it in range(maxit):
        Q=np.zeros((N,N)); r=hold.copy()
        for i in range(m):
            K=I[prod[i]]; Q[K,K]+=mu[i]; Q[K,up[i,K]]-=mu[i]
        for j in range(n):
            K=I[ful[j]]; Q[K,K]+=lam[j]; Q[K,dn[j,K]]-=lam[j]
            r[~ful[j]]+=lam[j]*c[j]
        Q[I,I]+=alpha
        V=np.linalg.solve(Q,r)
        np2=np.zeros_like(prod); nf=np.zeros_like(ful); 
        dp=np.full((m,N),np.inf); df=np.full((n,N),np.inf)
        for i in range(m):
            K=I[up[i]>=0]; dp[i,K]=V[up[i,K]]-V[K]
        for j in range(n):
            K=I[dn[j]>=0]; df[j,K]=V[dn[j,K]]-V[K]-c[j]
        eps=1e-6
        np2=np.where(np.abs(dp)<eps,prod,dp<0); nf=np.where(np.abs(df)<eps,ful,df<0)
        if (np2==prod).all() and (nf==ful).all(): break
        prod,ful=np2,nf
    # recurrent class: from reachable analysis starting at the state 0, find closed class
    adj=[[] for _ in range(N)]
    for k in range(N):
        for i in range(m):
            if prod[i,k]: adj[k].append(up[i,k])
        for j in range(n):
            if ful[j,k]: adj[k].append(dn[j,k])
    def reach(k):
        seen={k}; st=[k]
        while st:
            u=st.pop()
            for w in adj[u]:
                if w not in seen: seen.add(w); st.append(w)
        return seen
    R=reach(0)
    while True:
        ok=True
        for u in list(R):
            r2=reach(u)
            if len(r2)<len(R): R=r2; ok=False; break
        if ok: break
    return dict(S=S,idx=idx,prod=prod,ful=ful,dp=dp,df=df,R=R,V=V,g=alpha*V[0],it=it)
def deltas(A,c):
    A=np.array(A); m,n=A.shape
    Di=[tuple(int(A[k].max()) if k==i else int(A[k].min()) for k in range(m)) for i in range(m)]
    Dj=[]
    for j in range(n):
        js=max([k for k in range(n) if k!=j],key=lambda k:c[k]) if n>1 else j
        Dj.append(tuple(int(v) for v in A[:,js]))
    return Di,Dj
def violations(sol,A,c,tol=1e-4):
    Di,Dj=deltas(A,c); S=sol['S'];idx=sol['idx'];R=sol['R'];out=[]
    for k in R:
        s=S[k]
        for i,D in enumerate(Di):
            if not any(D): continue
            if sol['dp'][i,k]>tol:   # not produce at x
                t=s
                while True:
                    t=tuple(a+b for a,b in zip(t,D))
                    if t not in idx: break
                    if idx[t] in R and sol['dp'][i,idx[t]]<-tol: out.append(('P',i,s,t,sol['dp'][i,k],sol['dp'][i,idx[t]]))
        for j,D in enumerate(Dj):
            if not any(D): continue
            if sol['df'][j,k]<-tol:  # fulfil at x
                t=s
                while True:
                    t=tuple(a+b for a,b in zip(t,D))
                    if t not in idx: break
                    if idx[t] in R and sol['df'][j,idx[t]]>tol: out.append(('F',j,s,t,sol['df'][j,k],sol['df'][j,idx[t]]))
    return out
if __name__=="__main__":
    # sanity: paper Table 4 row h=(1,1), cB/cC=.2, products B(1,2),C(2,1): cost 45.970, bound 10
    s=solve([[1,2],[2,1]],[2,2],[1,1],[20,100],[1,1],[1,1],[10,10]); print(s['g'],s['it'],violations(s,[[1,2],[2,1]],[20,100]))
    s=solve([[1,1],[1,3]],[1,3],[1,5],[20,100],[1,1],[2.5,2.5],[10,10]); print(s['g'],'paper 223.980')
