import numpy as np
from tw5 import fam
rng=np.random.default_rng(2)
for m in(2,3,4,5,6,8):
    B=2000 if m<6 else 400;c=np.zeros(6,int);tot=0
    for rep in range(6):
        lam=10**rng.uniform(-2,2,B);q=1/(1+10**rng.uniform(-3,2,B));th=np.where(rng.uniform(size=B)<.2,0,10**rng.uniform(-3,1.0,B));p=1/(1+10**rng.uniform(-3,3,B))
        e=1-q;r0=1/(1-e+e*p);r=1+(r0-1)*rng.uniform(0,1,B)
        f,X,A,I=fam(m,lam,q,th,p,r); be=1/(1+th); n=len(I)
        rhs=np.zeros((B,n,m+1))
        for k in range(1,m+2): rhs[:,I[(k,k)],k-1]=1
        O=np.linalg.solve(np.swapaxes(A,1,2),rhs)
        e_=np.stack([q[:,None]*O[:,I[(i+1,m+1)],:]-(lam*p)[:,None]*O[:,I[(i,m)],:] for i in range(1,m+1)],1)*np.stack([be**i for i in range(1,m+1)],1)[:,:,None]
        sc=np.stack([O[:,I[(i+1,m+1)],:]*(be**i*q)[:,None] for i in range(1,m+1)],1).max(1,keepdims=True)+1e-300
        en=e_/sc
        c[0]+=(en[:,:,m].min(1)<-1e-9).sum()
        c[1]+=(en[:,:,:m].max((1,2))>1e-9).sum()
        c[3]+=(en[:,:,m-1].max(1)>1e-9).sum()
        et=np.stack([(lam/q)**(k-1) for k in range(1,m+1)],1)
        ag=(e_[:,:,:m]*et[:,None,:]).sum(2); c[2]+=((ag/((sc[:,0,:m]*et).sum(1))[:,None]).max(1)>1e-9).sum()
        tot+=B
    print(m,tot,'e_i(top)<0:',c[0],' some e_i(k)>0:',c[1],' aggregated e_i>0:',c[2],' k=m only:',c[3])
