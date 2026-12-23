from wheel import run
from fractions import Fraction as F
from itertools import product
import sys
def show(kind,hid,vals,p,b,zw=True):
    res=set()
    for t in product((0,1),repeat=3):
        W,ties,d=run(len(p),kind,hid,p,vals,b,zw,*t); res.add((tuple(W),d))
    return res
for hid in (True,False):
  for zw in (True,False):
    for n in range(2,9):
        for m in range(1,n):
            p=[F(m,n),F(n-m,n)]
            if p[0].denominator!=n: continue
            for W,d in show('show',hid,[1,3],p,4,zw):
                f='LAST<MIDDLE' if W[2]<W[1] else ''
                f+=' MIDDLE<FIRST' if W[1]<W[0] else ''; f+=' LAST<FIRST' if W[2]<W[0] else ''
                if f: print('hidden' if hid else 'visible','bust can win' if zw else 'bust never wins',p[0],[str(x) for x in W],[round(float(x),4) for x in W],d,f)
