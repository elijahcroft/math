# closed network, N customers, two equally efficient services: low (mu=1,la), high (c, c*la). maximise P(server busy).
import numpy as np, sys, time
def solve(N,la,c,verbose=False):
    st=[(i,h) for i in range(N+1) for h in range(N-i+1)]; ix={s:k for k,s in enumerate(st)}; n=len(st)
    A=np.zeros((2,n,n)); R=np.zeros(n)
    for (i,h) in st:
        k=ix[i,h]; l=N-i-h
        for a in (0,1):
            def t(s,r): A[a,k,ix[s]]+=r; A[a,k,k]-=r
            if h: t((i+1,h-1),h*c*la)
            if l: t((i+1,h),l*la)
            if i: t((i-1,h+a), c if a else 1.0)
        R[k]=1.0 if i else 0.0
    pol=np.array([1 if s[0]>=2 else 0 for s in st])
    def ev(pol):
        Q=A[pol,np.arange(n)]; M=np.hstack([Q[:,1:],-np.ones((n,1))]); x=np.linalg.solve(M,-R)
        return x[-1],np.concatenate([[0],x[:-1]])
    g0,_=ev(pol); g=g0
    for it in range(60):
        g,v=ev(pol); q=np.array([A[a]@v for a in (0,1)]); new=pol.copy()
        for k,s in enumerate(st):
            if s[0] and q[1-pol[k],k]>q[pol[k],k]+1e-10: new[k]=1-pol[k]
        if (new==pol).all(): break
        pol=new
    return g0,g,{s:int(pol[k]) for s,k in ix.items() if s[0]}
if __name__=="__main__":
    for N in (2,3,4,5,6,8,10,12):
        w=0;ex=None
        for la in (0.003,.01,.03,.1,.2,.3,.5,1,2,5):
            for c in (1.05,1.5,2,4,10,50):
                g0,g,p=solve(N,la,c)
                if g/g0-1>w: w=g/g0-1; ex=(la,c,g0,g,p)
        print(N,"max rel. improvement over 'low iff one inactive':",w, ex[:4] if ex else None)
        if ex and w>1e-9 and N<=5: print("   optimal policy differs at",[(s,a) for s,a in ex[4].items() if a!=(1 if s[0]>=2 else 0)])
