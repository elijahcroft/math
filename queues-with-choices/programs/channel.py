# two on/off channels, only the used one is seen. cost K per switch, reward 1 per unit time in the good state. average reward, discretised.
import numpy as np, random
def run(l01,l10,K,dt,N):
    r=l01+l10; pi=l01/r; pr=lambda t,s: pi+(s-pi)*np.exp(-r*t)
    a=np.array([pr(dt,0),pr(dt,1)]) # prob good after dt
    n=4*(N+1); ix=lambda c,s,k:(c*2+s)*(N+1)+min(k,N)
    P=np.zeros((2,n,n)); R=np.zeros((2,n)); 
    for c in (0,1):
        for s in (0,1):
            for k in range(N+1):
                i=ix(c,s,k); R[0,i]=c*dt
                P[0,i,ix(1,s,k+1)]+=a[c]; P[0,i,ix(0,s,k+1)]+=1-a[c]
                b=pr(k*dt,s); R[1,i]=b*dt-K
                for cc,w in ((1,b),(0,1-b)):
                    P[1,i,ix(1,c,1)]+=w*a[cc]; P[1,i,ix(0,c,1)]+=w*(1-a[cc])
    G=0.9998; pol=np.zeros(n,int); I=np.arange(n)
    for it in range(50):
        M=np.eye(n)-G*P[pol,I]; v=np.linalg.solve(M,R[pol,I]); g=v.min()*(1-G)
        q=R+G*np.einsum('aij,j->ai',P,v); new=np.where(q[1-pol,I]>q[pol,I]+1e-10,1-pol,pol)
        if (new==pol).all(): break
        pol=new
    return g/dt,pol.reshape(2,2,N+1)
random.seed(4)
for _ in range(14):
    l01=10**random.uniform(-1,1); l10=10**random.uniform(-1,1); K=10**random.uniform(-2,0)/max(l01,l10); r=l01+l10; dt=.05/r*1.0
    g,p=run(l01,l10,K,dt,120)
    th=np.argmax(p[0,0]) if p[0,0].any() else None
    mono=(np.diff(p[0,0])>=0).all()
    print(round(l01,3),round(l10,3),"K",round(K,3),"g",round(g,4),"switch when good, other last bad:",p[1,0].any(),"other last good:",p[1,1].any(),"bad/other bad threshold idx",th,"monotone",mono)
