# denser sample of g in [g*, 6n^4]: candidate is an equilibrium (exact)
from core import *
from t7 import hop_ok, root
import sys
for n in (4,6,8,10,12):
    gs=root(hop_ok,n,F(1),F(10**7)); top=6*n**4; N=30; bad=0
    for t in range(N+1):
        g=F(float(gs)*(top/float(gs))**(t/N)*1.0000001).limit_denominator(1000)
        if g<gs: continue
        x=cand(n,g); L=solve(x,g)
        for k in range(n//2):
            v,y,_=best_reply(x[:k]+x[k+1:],g)
            if v>L[k]: bad+=1
    print(n,'31 values of g between g* and 6n^4: violations',bad,flush=True)
