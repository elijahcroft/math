# grid re-check (uses only solve, not the breakpoint walker): candidate has no profitable move at g slightly above g*, and one at 0.98 g*
from core import *
from t7 import hop_ok, root
for n in (4,6,8,10,12):
    m=n//2; gs=root(hop_ok,n,F(1),F(10**7))
    for fac,expect in ((F(1001,1000),False),(F(98,100),True)):
        g=(gs*fac).limit_denominator(10**5); x=cand(n,g); L=solve(x,g); found=False
        for k in range(1,m+1):
            rest=x[:k-1]+x[k:]; N=1200
            pts=[F(t,N) for t in range(N+1)]+[x[i]-(x[i]-x[i-1])*F(t,400) for i in range(1,m) for t in range(0,60)]
            for y in pts:
                if share_at(rest,y,g)>L[k-1]: found=True
        assert found==expect,(n,fac)
    print(n,'grid check ok',flush=True)
