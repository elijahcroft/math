from ftw import w
import numpy as np
for m in (2,3,4,5,6,7,8,10,12):
    best=(-1,)
    for q in np.arange(0.5,1.0,0.02):
        for lam in 10**np.arange(-2.5,1,0.05):
            v=[w(m,p,lam,1.0,q)[0] for p in (0,1e-1,.5,.9,1)]
            d=max(np.diff(v))/v[0]
            if d>best[0]: best=(d,q,lam,v)
    print(m,best)
