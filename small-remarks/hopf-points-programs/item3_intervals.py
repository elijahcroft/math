import numpy as np
from hopf_full import *
al,K,G,B,kap,be,xi=0.04,150,375,0.015,1e4,1e-5,0.17
fm=lambda m:max([i[4] for i in count(gparams(al,K,B*G/kap,K/(G*kap),be,xi,m),m,500)[1]]+[-1])
def bis(lo,hi,lev,below): # fm-lev changes sign between lo,hi
    for _ in range(40):
        m=np.sqrt(lo*hi)
        if (fm(m)<lev)==below: lo=m
        else: hi=m
    return lo
print('level j=1 (F=0): Hopf points for mu <',bis(1e-8,1e-5,0,False),'none up to',bis(1e-4,1e-3,0,True),'then again up to mu_max^1 =',bis(1e-3,5e-3,0,False))
print('level j=2 (F=1): mu_max^2 =',bis(1e-9,1e-6,1,False),' max of F for mu in [1e-6,1e-2]:',max(fm(m) for m in 10**np.linspace(-6,-2,60)))
