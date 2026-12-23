# exact check: candidate is an equilibrium for g>=g*(n) (grid), and not just below; local slope sign at g_loc
from core import *
from t7 import hop_ok, loc_ok, root
from t5 import slope
import sys, time
ns=[int(a) for a in sys.argv[1:]]
def maxgain(n,g):
    x=cand(n,g); L=solve(x,g); best=None
    for k in range(n//2):
        v,y,_=best_reply(x[:k]+x[k+1:],g)
        if best is None or v-L[k]>best[0]: best=(v-L[k],k+1,y)
    return best,x
for n in ns:
    t=time.time(); m=n//2
    gs=root(hop_ok,n,F(1),F(10**7)); gl=root(loc_ok,n,F(1),F(10**7))
    gs_hi=F(int(gs*10**6)+1,10**6); gs_lo=F(int(gs*10**6)-1,10**6)
    res=[]
    for g in [gs_hi, gs*F(101,100), gs*F(3,2), gs*4, gs*30, F(6*n**4), F(10**9)]:
        g=F(g).limit_denominator(10**6)
        (gain,k,y),x=maxgain(n,g); res.append((float(g),float(gain)))
        assert gain==0,(n,g,gain,k,y)
    (gain,k,y),x=maxgain(n,gs_lo)
    assert gain>0 and k==m and x[m-2]-F(1,n)<y<x[m-2],(n,gain,k,y)
    xm1=x[m-2]
    # more points below: candidate fails
    for g in [gs*F(9,10),(gs+gl)/2,gl*F(101,100)]:
        g=F(g).limit_denominator(10**6)
        (gain2,k2,y2),_=maxgain(n,g); assert gain2>0
    # local slope of firm m moving left: >=0 iff g>=g_loc
    for g,exp in [(gl*F(1001,1000),True),(gl*F(999,1000),False),(gl/3,False),(F(1,2),False)]:
        g=F(g).limit_denominator(10**6); x=cand(n,g); s=slope(x,m-1,-1,g)
        assert (s>=0)==exp,(n,g,s)
    print(n,'ok: equilibrium at',[r[0] for r in res],'; fails just below g*=%.6f (gain %.3e by firm %d to y=%.6f, x_{m-1}=%.6f); g_loc=%.6f'%(gs,gain,k,y,xm1,gl),' %.1fs'%(time.time()-t),flush=True)
