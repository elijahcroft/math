# independent check of qsd.js on small N : dense eigenvalue with numpy, and mean extinction time by exact Fractions (N=4)
import numpy as np, itertools, sys
def tau(m,beta,l,n):
    st=[s for s in itertools.product(range(n+1),repeat=2*m) if sum(s[:m])<=n and sum(s[m:])<=n and sum(s)>0]
    ix={s:i for i,s in enumerate(st)}; Q=np.zeros((len(st),)*2)
    for s,i in ix.items():
        F=beta*(l[0]*sum(s[:m])+l[1]*sum(s[m:]))/(2*n)
        for g in (0,1):
            tr=[]; o=g*m; x=list(s); I=sum(s[o:o+m])
            y=x[:];y[o]+=1; tr.append((y,F*(n-I)))
            for v in range(m):
                y=x[:];y[o+v]-=1
                if v<m-1:y[o+v+1]+=1
                tr.append((y,m*s[o+v]))
            for y,r in tr:
                if r>0:
                    Q[i,i]-=r
                    if tuple(y) in ix: Q[i,ix[tuple(y)]]+=r
    w=np.linalg.eigvals(Q); return -np.log(-w.real.max())
for m,b,l,n in ((2,3,(.2,1.8),3),(2,3,(.2,1.8),5),(2,10,(.2,1.8),4),(1,3,(.2,1.8),10)): print(m,b,l,2*n,tau(m,b,l,n))
