# test the Abel-summation route
import numpy as np
from tw5 import fam
rng=np.random.default_rng(2)
for m in(1,2,3,4,5,6,8):
    B=2000 if m<6 else 400;c=np.zeros(6,int);tot=0
    for rep in range(6):
        lam=10**rng.uniform(-2,2,B);q=1/(1+10**rng.uniform(-3,2,B));th=np.where(rng.uniform(size=B)<.2,0,10**rng.uniform(-3,1.0,B));p=1/(1+10**rng.uniform(-3,3,B))
        e=1-q;r0=1/(1-e+e*p);r=1+(r0-1)*rng.uniform(0,1,B)
        f,X,A,I=fam(m,lam,q,th,p,r); be=1/(1+th); n=len(I)
        rhs=np.zeros((B,n,m+1))
        for k in range(1,m+2): rhs[:,I[(k,k)],k-1]=1
        O=np.linalg.solve(np.swapaxes(A,1,2),rhs)  # O[:,state,start]
        O1=np.stack([O[:,I[(i,m+1)],:]*(be**(i-1))[:,None] for i in range(1,m+2)],1) # beta^{i-1}O(i,m+1)
        E=O1[:,1:,:]-O1[:,:1,:]   # E_i, i=1..m, per start
        sc=O1.max(1,keepdims=True)[:,:,:]+1e-300
        En=E/sc
        c[0]+=(En[:,:,m].min(1)<-1e-9).sum()          # top start: want >=0
        c[1]+=(En[:,:,:m].max((1,2))>1e-9).sum()      # each k<=m: want <=0
        et=np.stack([(lam/q)**(k-1) for k in range(1,m+1)],1)
        ag=(E[:,:,:m]*et[:,None,:]).sum(2); ags=(O1[:,:,:m]*et[:,None,:]).sum(2).max(1)
        c[2]+=((ag/ags[:,None]).max(1)>1e-9).sum()
        d=np.stack([(f[:,I[(i,m)]]-f[:,I[(i,m+1)]])*be**(-i) for i in range(1,m+1)],1)
        if m>1: c[3]+=((d[:,1:]-d[:,:-1]).max(1)>1e-9*d.max(1)).sum()
        c[4]+=(d.min(1)<-1e-9*d.max(1)).sum()
        tot+=B
    print(m,tot,'E_i(top)<0:',c[0],' some E_i(k)>0:',c[1],' aggregated E_i>0:',c[2],' u not decreasing:',c[3],' d<0:',c[4])
