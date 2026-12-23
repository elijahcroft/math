from fractions import Fraction as F
from simo2 import ms
# smallest-looking example: short gaps rate r*l, long gaps rate l, weights (1-1/k,1/k)
best=[]
for k in(3,4,5,6,8,10,20):
  for ratio in(20,50,100,200,1000):
    v=[]
    for e in range(-60,30):
        l=2.0**(e/4)
        f=lambda s:(1-1/k)*s/(ratio+s)+s/(1+s)/k
        s=1/l; fp=(1-1/k)*ratio/(ratio+s)**2+1/(1+s)**2/k
        v.append((1+1/(1-s*fp/f(s)),l))
    up=0;pk=(0,0);bestp=None
    for x,l in v:
        if x>pk[0]: pk=(x,l)
        if pk[0]-x>up: up=pk[0]-x;bestp=(pk,(x,l))
    if up>0: print(k,ratio,round(up,4),bestp)
