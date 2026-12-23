from math import comb,gcd
from fractions import Fraction as F
# own exact test: P(Bin(n,a/d) >= c n) strictly decreasing over n multiple of the denominator of c, for a/d <= c < 1
def tail(n,k,a,d): return sum(comb(n,j)*a**j*(d-a)**(n-j) for j in range(k,n+1)) # over d^n
bad=0;N=0;ctrl=0;C=0
for d in range(2,8):
  for a in range(1,d):
    if gcd(a,d)>1: continue
    for m in range(2,13):
      for c in range(1,m):
        if gcd(c,m)>1: continue
        ok=F(a,d)<=F(c,m)
        prev=None
        for t in range(1,max(2,48//m)+1):
          n=m*t; cur=F(tail(n,c*t,a,d),d**n)
          if prev is not None:
            if ok:
              N+=1; bad+= not cur<prev
            else:
              C+=1; ctrl+= not cur<prev
          prev=cur
print("p<=c pairs",N,"violations",bad,"| control p>c pairs",C,"not decreasing",ctrl)
