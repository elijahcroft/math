# Schreiber: count sign changes of lambda-1 over tau (floating point) for random parameters, equal and unequal mortality
import numpy as np
rng=np.random.default_rng(1); t=np.concatenate([[0],np.logspace(-4,5,6000)])
def changes(b,m,d):
    g=[np.exp(-m[i]*t)*(1+b[i]*t) for i in(0,1)]
    tr=(1-d)*(g[0]+g[1]); det=(1-2*d)*g[0]*g[1]; lam=tr/2+np.sqrt(np.maximum(tr*tr/4-det,0))
    s=np.sign(np.where(abs(lam-1)<1e-11,0,lam-1))[1:]; s=s[s!=0]; return int((s[1:]!=s[:-1]).sum())
for eq in (True,False):
    c={}
    for _ in range(12000):
        d=rng.random(); m=10**rng.uniform(-2,1,2); 
        if eq: m[1]=m[0]
        b=10**rng.uniform(-2.5,2.5,2)
        if rng.random()<.1: b[0]=0
        if b.sum()<=m.sum()*1.0001: continue
        k=changes(b,m,d); c[k]=c.get(k,0)+1
    print('equal mortality' if eq else 'any mortality','number of crossings of 1 -> cases',c)
