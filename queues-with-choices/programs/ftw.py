import numpy as np, random
def w(m,p,lam,mu,q):
    # states (i,j) position i of j, 1<=i<=j<=m+1 ; threshold x=m+p: arrival finding j in system joins surely if j<m, w.p. p if j=m
    st=[(i,j) for j in range(1,m+2) for i in range(1,j+1)]; ix={s:k for k,s in enumerate(st)}; n=len(st)
    A=np.zeros((n,n)); b=-np.ones(n)
    for (i,j),k in ix.items():
        def t(s,r):
            A[k,k]-=r
            if s: A[k,ix[s]]+=r
        a=lam*(1 if j<m else p if j==m else 0)
        if a: t((i,j+1),a)
        if i==1:
            t(None,mu*q)
            if j>1: t((j,j),mu*(1-q))
        else:
            t((i-1,j-1),mu*q); t((i-1,j),mu*(1-q))
    x=np.linalg.solve(A,b); return x[ix[m+1,m+1]]-x[ix[m,m]], x[ix[m+1,m+1]]
if __name__=="__main__":
    random.seed(1); bad=0;bad2=0
    for it in range(1500):
        m=random.randint(1,10); q=random.choice([random.random(),10**random.uniform(-3,0)]); lam=10**random.uniform(-2.5,2.5)
        v=[w(m,p,lam,1.0,q) for p in np.linspace(0,1,11)]
        d=np.diff([y[0] for y in v])/v[0][1]; e=np.diff([y[1] for y in v])/v[0][1]
        if d.max()>1e-9: bad+=1; print(m,q,lam,d.max()) if bad<8 else None
        if e.min()<-1e-9: bad2+=1
    print("violations of 'difference decreasing in p':",bad," w_{m+1} not increasing:",bad2)
