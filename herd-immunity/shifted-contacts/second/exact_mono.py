# Exact (Fractions) test of: for equal z, F(lam2) > F(lam1) when lam0 <= lam1 < lam2.
# e^{-lam_i t} = u^(e_i t). pi1 rational -> z1, F1 exact. pi2 is bracketed adaptively: z decreasing in pi, F increasing in pi.
#   z2(lo) >= z1  =>  true pi2 >= lo  =>  F2(true) >= F2(lo);   PROVED if F2(lo) > F1.
#   z2(hi) <= z1  =>  true pi2 <= hi  =>  F2(true) <= F2(hi);   DISPROVED if F2(hi) <= F1.
from fractions import Fraction as Fr
from lib import *
import sys, time
laws = {'const':[(Fr(1),1)], 'two':[(Fr(1,2),1),(Fr(1,2),3)], 'zero-or-2':[(Fr(1,2),0),(Fr(1,2),2)],
        'super 1%':[(Fr(99,100),0),(Fr(1,100),20)], 'super 1% +base':[(Fr(99,100),1),(Fr(1,100),20)],
        'super 0.1%':[(Fr(999,1000),1),(Fr(1,1000),30)]}
def mk(law,u,e): return lambda k: sum(p*u**(e*k*t) for p,t in law)
def mkexp(l): return lambda k: 1/(1+k*l)
t0=time.time(); cnt=0; proved=0; disproved=0; undecided=0; minmargin=None
n=int(sys.argv[1])
for name,law in list(laws.items())+[('exp',None)]:
    for u in (Fr(1,2),Fr(9,10),Fr(99,100)):
        if name.startswith('super') and u==Fr(1,2): continue
        for (e0,e1,e2) in ((1,1,2),(1,2,3),(1,1,4)):
            if name=='exp': phis=[mkexp((1/u-1)*e) for e in (e0,e1,e2)]
            else: phis=[mk(law,u,e) for e in (e0,e1,e2)]
            mus=[mu(m,phis[0]) for m in range(n+1)]
            for pi1 in (Fr(1,10),Fr(9,10)):
                z1,F1,_=zF(n,phis[1],pi1,mus)
                lo,hi=pi1,Fr(1); res=None
                for step in range(300):
                    mid=(lo+hi)/2
                    z2,F2,_=zF(n,phis[2],mid,mus)
                    if z2>=z1:
                        lo=mid
                        if F2>F1: res='P'; break
                    else:
                        hi=mid
                        if F2<=F1: res='D'; break
                cnt+=1
                if res=='P': proved+=1
                elif res=='D': disproved+=1; print('VIOLATION',n,name,u,e0,e1,e2,pi1)
                else: undecided+=1; print('undecided',n,name,u,e0,e1,e2,pi1)
print('n',n,'cases',cnt,'proved',proved,'violations',disproved,'undecided',undecided,'sec',round(time.time()-t0,1),flush=True)
