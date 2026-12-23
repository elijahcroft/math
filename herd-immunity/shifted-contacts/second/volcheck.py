# Exact check of the volume representation:
#   P(C_0 >= d | conn'_k) = Vol{1>=y_1>=..>=y_{k-1}, y_j>=phi1(j), y_j>=phi0(j) for j<d} / Vol{1>=y_1>=..>=y_{k-1}, y_j>=phi1(j)}
# left side from the triangular systems (tp2.py functions), right side by iterated polynomial integration.
from fractions import Fraction as Fr
from math import comb, factorial
import random, sys
sys.argv = [sys.argv[0],'0','2','0']
from tp2 import hvals, gconn
def vol(lows):
    # Vol{1 >= y_1 >= ... >= y_m, y_j >= lows[j-1]}
    poly=[Fr(1)]            # function of y_j (the variable just above)
    for lo in reversed(lows):
        integ=[Fr(0)]+[c/(i+1) for i,c in enumerate(poly)]
        at_lo=sum(c*lo**i for i,c in enumerate(integ))
        integ[0]-=at_lo; poly=integ
    return sum(poly)        # evaluate at 1
random.seed(5); N=7; cnt=0
for trial in range(40):
    u = Fr(random.randint(1,99),100); a=random.randint(1,3); b=a+random.randint(0,4)
    ts=[random.choice([0,1,2,5]) for _ in range(2)]; ws=[random.choice([1,3,50]) for _ in range(2)]; W=sum(ws)
    if max(ts)==0: continue
    phi0=lambda k: sum(Fr(w,W)*u**(a*k*t) for w,t in zip(ws,ts))
    phi1=lambda k: sum(Fr(w,W)*u**(b*k*t) for w,t in zip(ws,ts))
    c=gconn(N,phi0); g1=gconn(N,phi1)
    for k in range(1,N+1):
        w=[comb(k-1,d-1)*c[d]*hvals(k-d,d,phi0,phi1)[k-d] for d in range(1,k+1)]
        assert sum(w)==g1[k]
        V=vol([phi1(j) for j in range(1,k)])
        assert V*factorial(k-1)==g1[k]
        for d in range(1,k+1):
            lhs=sum(w[d-1:])/g1[k]
            rhs=vol([max(phi1(j), phi0(j)) if j<d else phi1(j) for j in range(1,k)])/V
            assert lhs==rhs,(trial,k,d); cnt+=1
print('volume representation verified exactly in',cnt,'cases')
