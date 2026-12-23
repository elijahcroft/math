# my own check, from the definitions: exact fractions, all sets of buyers enumerated
from fractions import Fraction as F
from itertools import combinations
bundles=[{0},{1},{2},{3},{4},{5},{6},{0,1,3,5},{0,2,3,4,6},{0,1,2,4,5,6}]
n=len(bundles)
feas=[C for k in range(n+1) for C in combinations(range(n),k) if sum(len(bundles[i]) for i in C)==len(set().union(*[bundles[i] for i in C]) if C else set())]
print('feasible sets of buyers',len(feas))
def bids(b0): return [F(b0)]+[F(10)]*6+[F(37),F(48),F(58)]
def setup(b0):
    b=bids(b0); val=lambda C:sum((b[i] for i in C),F(0))
    s=sorted(feas,key=val,reverse=True); W=s[0]; assert val(s[0])>val(s[1])
    v={j:max(val(C) for C in feas if j not in C)-(val(W)-b[j]) for j in W}
    cons={}
    for C in feas:                       # sum of p over W minus C >= bids of C minus W
        R=frozenset(set(W)-set(C)); need=sum((b[j] for j in C if j not in W),F(0))
        if R: cons[R]=max(cons.get(R,F(0)),need)
        else: assert need<=0
    return b,W,v,cons
def claim(d):
    d=F(d); return [F(69,7)+F(36,35)*d,F(65,7)-F(9,35)*d,F(69,7)-F(6,35)*d,F(60,7)-F(18,35)*d,F(69,7)-F(6,35)*d,F(65,7)-F(9,35)*d,F(69,7)-F(6,35)*d]
R1,R2,R3=frozenset({0,1,3,5}),frozenset({0,2,3,4,6}),frozenset({0,1,2,4,5,6})
prev=None
for d in [F(i,8) for i in range(9)]:
    b,W,v,cons=setup(10+d); p=claim(d); assert W==(0,1,2,3,4,5,6)
    ok=all(sum(p[i] for i in R)>=c for R,c in cons.items()) and all(0<=p[i]<=b[i] for i in W)
    lam={R1:d/5,R2:F(4,7)+2*d/7,R3:F(9,7)+19*d/35}
    tight=all(sum(p[i] for i in R)==cons[R] for R in lam)
    kkt=all(l>=0 for l in lam.values()) and all(p[i]-v[i]==sum((l for R,l in lam.items() if i in R),F(0)) for i in W)
    print('bid',b[0],'winners',W,'Vickrey',[str(v[i]) for i in W][:2],'payment',p[0],'in core',ok,'tight',tight,'nearest point',kkt,'rate','' if prev is None else (p[0]-prev)*8)
    prev=p[0]; last=(b,v,cons,p)
# second route, without the claimed answer: Dykstra projection in floats
import numpy as np
for d in (0,1):
    b,W,v,cons=setup(10+d); x=np.array([float(v[i]) for i in W]); H=[(np.array([-1.0 if i in R else 0 for i in W]),-float(c)) for R,c in cons.items() if c>0]+[(np.eye(7)[i],float(b[i])) for i in range(7)]
    I=[np.zeros(7) for _ in H]
    for _ in range(6000):
        for k,(a,c) in enumerate(H):
            y=x+I[k]; t=max(0,(a@y-c)/(a@a)); x=y-t*a; I[k]=y-x
    print('numerical projection, bid',10+d,'payment of buyer 0:',round(x[0],8),'claimed',round(float(claim(d)[0]),8))
