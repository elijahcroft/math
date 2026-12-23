import numpy as np
from arts9 import cost
from arts5 import T
from arts14 import setup, second
t=T(8,3); setup(t); M=8; best=[]
for mu2 in (.6,.7,.8):
 for q02 in (.05,.1):
  for q10 in (50.,100.):
   for le in (.1,.2,.3):
    lam=[.01,1e5,.01]; q=[[0,.5,q02],[q10,0,0],[0,3,0]]; C=cost(lam,q,4,le,M)
    for ce in np.arange(1.1,1.6,.01):
     V,acc,D=t.solve([1.,mu2],lam,q,C,ce,1e-4)
     if max(t.n[acc])>5: continue
     d0=D[t.i00]-ce; d1=D[t.i10]-ce; g=np.maximum(-d0,d1); g=np.where(np.isfinite(g),g,9); k=int(np.argmin(g)); best.append((float(g[k]),t.tr[k],mu2,q02,q10,le,round(float(ce),2)))
best.sort(); print(best[:4])
