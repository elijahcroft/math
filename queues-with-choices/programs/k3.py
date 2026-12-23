import numpy as np, itertools
from gain import erl,f
def beta(d,rho):
    k=len(d);N=1<<k;A=np.zeros((N,N))
    for s in range(N):
        for i in range(k):
            if not s>>i&1: A[s|1<<i,s]+=rho;A[s,s]-=rho;break
        for i in range(k):
            if s>>i&1: A[s^(1<<i),s]+=d[i];A[s,s]-=d[i]
    A[-1]=1;y=np.zeros(N);y[-1]=1
    return np.linalg.solve(A,y)[-1]
for k,rhos in ((3,(0.003,.03,.1,.3,1,3,10,50)),(4,(.03,.034,.05,.1,.5,1,5))):
    for rho in rhos:
        e=f(k+1,rho);Z0=(e-k)*(1-erl(k,rho));best=(-9,)
        # d_k=t ; others = t + nonneg split
        for x in (0.002,.005,.01,.02,.05,.1,.2,.4,.8,1.5,3):
            t=1/(k+x); rem=1-k*t
            G=np.linspace(0,1,6)
            for sp in itertools.product(G,repeat=k-2):
                if sum(sp)>1+1e-9: continue
                sh=sorted(list(sp)+[1-sum(sp)],reverse=True); d=[t+rem*y for y in sh]+[t]
                z=(e-1/t)*(1-beta(d,rho))-Z0
                if z>best[0]: best=(z,x,[round(y,2) for y in sh])
        print(k,rho,"best Z-Zbar",best)
