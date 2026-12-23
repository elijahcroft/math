from ftw import w
import numpy as np
a=w(25,0.0,0.1,1.0,0.5); print("check formula (2.9), slope 1/((q-1)lam-(q-2)q mu) =",1/(-.5*.1+1.5*.5), a[0], "w_26:",a[1], (26.5)/(-.05+.75))
for m in (4,5,8,12,16,20,24):
    best=(-1,)
    for q in np.arange(0.1,1.0,0.1 if m>12 else 0.04):
        for lam in 10**np.arange(-1.6,0.6,0.1):
            ps=(0,.05,.1,.2,.3,.4,.6,1); v=[w(m,p,lam,1.0,q)[0] for p in ps]
            i=int(np.argmax(v)); d=(v[i]-v[0])/v[0]
            if d>best[0]: best=(d,round(q,3),round(lam,4),ps[i],v[0],v[i],v[-1])
    print(m,best)
