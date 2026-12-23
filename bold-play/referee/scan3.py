import sys, time, numpy as np
from scan import scan
# bisect the upper boundary in a of the violation region for each r (assuming an interval near the top)
depth=int(sys.argv[2])
for r in [float(x) for x in sys.argv[1].split(',')]:
    lo=None
    # coarse downward search
    grid=[r*k/100 for k in range(99,0,-1)]
    for a in grid:
        m=scan(r,a,depth=depth)[0]
        if m>1e-9: lo=a; break
    if lo is None: print("r=%.3f none"%r); continue
    hi=lo+r/100
    for _ in range(12):
        mid=(lo+hi)/2
        if scan(r,mid,depth=depth)[0]>1e-9: lo=mid
        else: hi=mid
    A=1+lo; rho=A/(1+r)
    print("r=%.3f  a*=%.5f  rho*=%.5f  r^2+r-1=%.5f  (C)-bound? rho(1+r rho+r rho^2)=%.4f  rho+rho^2=%.4f rho(1+r rho)=%.4f"%(r,lo,rho,r*r+r-1,rho*(1+r*rho+r*rho**2),rho+rho*rho,rho*(1+r*rho)),flush=True)
