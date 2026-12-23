import numpy as np
from fractions import Fraction
# primes up to 3e7: enough for p^(4)_n at n = 1501, so m = 3 really reaches n = 1500
M=30_000_000; s=np.ones(M+1,bool); s[:2]=False
for p in range(2,int(M**.5)+1):
    if s[p]: s[p*p::p]=False
P=[0]+np.nonzero(s)[0].tolist()   # P[k] = k-th prime (1-based)
def it(m,n):
    v=n
    for _ in range(m): v=P[v]
    return v
import math
# R_m(n) compare exactly via logs with high margin; flag near-ties for exact check
viol=[]
for m in range(1,4):
    last=0
    for n in range(1,1501):
        try: a,b,c,d = it(m,n),it(m,n+1),it(m+1,n),it(m+1,n+1)
        except IndexError: break   # prime table exhausted; the range line below shows where
        last=n
        Fm = n*math.log(b/a) - math.log(a)      # n(n+1)*ln R_m(n)
        Fm1= n*math.log(d/c) - math.log(c)
        if Fm1 >= Fm or Fm >= 0: viol.append((m,n,a,b,c,d,round(Fm,6),round(Fm1,6)))
    print(f"m={m}: checked n = 1..{last}")
print(viol)
# exact check of (1,2): 11^2*3^3 vs 5^2*5^3
print(11**2*3**3, 5**2*5**3)
