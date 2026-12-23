# critical inflation rate: largest a with W(1/r) >= w/q (exact enclosures, bisection), and an exact search on both sides of it
from fractions import Fraction as F
import random
from exact import excess
from exact2_thr import thr
def crit(r,w,lo,hi,it=26):
    # predicate monotone in a (V decreases with a)
    def ok(a):
        l,h,x=thr(r,a,w,400)
        return True if l>=x else (False if h<x else None)
    if ok(lo) is not True: return None
    for _ in range(it):
        m=(lo+hi)/2; m=F(round(m*10**9),10**9); k=ok(m)
        if k is None: break
        if k: lo=m
        else: hi=m
    return lo,hi
rng=random.Random(3)
rows=[(F(2),F(3,10)),(F(2),F(33,100)),(F(2),F(1,4)),(F(3,2),F(39,100)),(F(3,2),F(3,10)),(F(3),F(6,25)),(F(11,10),F(47,100)),
      (F(4,5),F(111,200)),(F(4,5),F(11,20)),(F(4,5),F(53,100)),(F(7,10),F(117,200)),(F(9,10),F(51,100))]
print("r, w, 1/(1+r), critical a (bracket), upper end of the bad range (1/r.. or r for r>1; r^2+r-1 for r<1), exact violations at 0.97a*, at 1.03a*")
for r,w in rows:
    top=min(r,1/r) if r>1 else r*r+r-1
    c=crit(r,w,F(1,10**7),top)
    if c is None: print(r,w,"not optimal even at a=1e-7");continue
    a=c[0]; res=[]
    for fac in (F(97,100),F(103,100)):
        aa=F(round(a*fac*10**5),10**5)
        v=excess(r,aa,w,cap=60,pairs=900,N=40,rng=rng); res.append((float(aa),v[0],v[3]))
    print(float(r),float(w),round(float(1/(1+r)),5),float(c[0]),float(c[1]),float(top),res)
