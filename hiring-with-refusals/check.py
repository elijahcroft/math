# own exact check of the hiring problem, straight from the definition. n applicants in random order; the i-th best refuses with probability q[i-1].
# state: (stage, tuple of relative ranks seen so far with refusal flags). Offers to ANYONE allowed. Value = chance to hire the best.
from fractions import Fraction as F
from itertools import permutations
from functools import lru_cache
import random, time
def solve(n,q):
    perms=list(permutations(range(1,n+1)))
    # weight of a true order = product of q over refusers; a history = (relative order of the first r, set of refusers' positions)
    def rel(p): s=sorted(p); return tuple(s.index(x) for x in p)
    @lru_cache(None)
    def val(r,order,ref):   # joint value sum over true orders consistent with 'order' (counted, not normalised)
        if r==n: return F(0)
        tot=F(0)
        for new in range(r+1):
            o=tuple(x+(x>=new) for x in order)+(new,)
            a=val(r+1,o,ref)                                  # pass
            b=hit(r+1,o,ref)+val(r+1,o,ref+(r,))              # offer to applicant r (0-based position)
            tot+=max(a,b)
        return tot
    groups={}
    for p in perms:
        for r in range(1,n+1): groups.setdefault((r,rel(p[:r])),[]).append(p)
    @lru_cache(None)
    def hit(r,o,ref):       # last seen gets an offer, is the best, accepts
        if o[-1]!=0: return F(0)
        t=F(0)
        for p in groups[(r,o)]:
            if p[r-1]==1:
                w=1-q[0]
                for i in ref: w*=q[p[i]-1]
                t+=w
        return t
    best=val(0,(),())/len(perms)
    def thr(s):
        t=F(0)
        for p in perms:
            w=F(1); m=n+1
            for i,x in enumerate(p):
                if x<m:
                    m=x
                    if i>=s:
                        if x==1: t+=w*(1-q[0]); break
                        w*=q[x-1]
                elif x==1: break
            
        return t/len(perms)
    return best,max(thr(s) for s in range(n))
rng=random.Random(11); t=time.time(); n1=b1=n2=b2=0
while time.time()-t<80:
    n=rng.choice((3,4,4,5)); q=[F(rng.randint(0,12),12) for _ in range(n)]
    if rng.random()<.75: q[1:]=sorted(q[1:],reverse=True)
    mono=all(q[i]>=q[i+1] for i in range(1,n-1)); b,h=solve(n,q); assert h<=b
    if mono: n1+=1; b1+=h!=b
    else: n2+=1; b2+=h!=b
print("condition holds:",n1,"cases, threshold rule not optimal in",b1,"| condition fails:",n2,"cases, not optimal in",b2)
