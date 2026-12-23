# Haviv-Ravner: from every possible first slope, place the classes one after the other by their first-order conditions.
# An equilibrium is a start for which the slope left after the last class is 0 (floating point; stable form of the integral).
import random,math
from collections import Counter
rnd=random.Random(5)
def rest(s,r,m):
    L=1-sum(r); t=0.; I=0.
    for ri,mi in zip(r,m):
        a=L-s*t                                  # line L(u)=a+s u on this piece, a>0
        M=lambda x:(I+(s/a)*((x/(a+s*x))**2-(t/L)**2))/(x*x)
        lo=t; hi=max(2*t,1e-9)
        if t>0 and M(t)<mi: return None          # cannot happen: M falls and m falls
        while M(hi)>mi: hi*=2
        for _ in range(200):
            x=(lo+hi)/2
            if x in (lo,hi): break
            if x>0 and M(x)>mi: lo=x
            else: hi=x
        x=hi; I+=(s/a)*((x/(a+s*x))**2-(t/L)**2); L=a+s*x; t=x; s-=ri/x
        if s<=0: return -1. if ri is not r[-1] else s
    return s
kinds=Counter(); gone=0
for g in range(1500):
    n=rnd.randint(1,6); w=[rnd.random()+.02 for _ in range(n)]; tot=rnd.uniform(.03,.98); r=[tot*x/sum(w) for x in w]; m=sorted([10**rnd.uniform(-2.5,2.5) for _ in range(n)],reverse=True); al=1-tot
    s0=m[0]*al**3; pat=''                        # the first class exists only for s > m_1 alpha^3
    for k in range(700):
        v=rest(s0*(1+10**(-7+k*.03)),r,m)
        if v is None: gone+=1; continue
        pat+='+' if v>0 else '-'
    d=''.join(x for i,x in enumerate(pat) if i==0 or pat[i-1]!=x); kinds[d]+=1
print("sign pattern of the slope left over, as the first slope grows:",dict(kinds),"| dropped points",gone)
