# own exact check, straight from the definition: every client is active independently; the repairman visits the active ones in the fixed order;
# cost = expected sum of arrival times of active clients.
from fractions import Fraction as F
from itertools import permutations, product
import random, time
def table(y,p):
    n=len(y); T=[]
    for a in product((0,1),repeat=n):
        w=F(1)
        for i in range(n): w*=p[i] if a[i] else 1-p[i]
        if w: T.append((a,w))
    return T
def cost(o,y,T):
    tot=F(0)
    for a,w in T:
        x=t=s=0
        for i in o:
            if a[i]: t+=abs(y[i]-x); x=y[i]; s+=t
        tot+=w*s
    return tot
def skips(o,y):
    return any(y[o[i]]*y[o[j]]>0 and abs(y[o[j]])<abs(y[o[i]]) for i in range(len(o)) for j in range(i+1,len(o)))
def run(nl,nr,sec,seed):
    rng=random.Random(seed); t=time.time(); n=bad=0; mn=None
    while time.time()-t<sec:
        y=[-v for v in rng.sample(range(1,30),nl)]+rng.sample(range(1,30),nr); p=[F(rng.randint(1,10),10) for _ in y]; T=table(y,p)
        A=min(cost(o,y,T) for o in permutations(range(nl+nr)) if not skips(o,y)); B=min(cost(o,y,T) for o in permutations(range(nl+nr)) if skips(o,y))
        n+=1; bad+=B<=A; g=(B-A)/A; mn=g if mn is None else min(mn,g)
    print(f"{nl} left, {nr} right: {n} instances, best order skips or ties in {bad}, smallest relative gap {float(mn):.2e}")
run(1,3,12,1); run(1,4,28,2); run(2,2,12,3); run(2,3,28,4)
y=[-9,-12,4,10,18]; p=[F(1,2),F(1,5),F(7,10),F(3,10),F(1)]; T=table(y,p)
for pre in ((0,2,3),(2,0,3)): print("prefix",pre,"L2 R3:",cost(pre+(1,4),y,T),"R3 L2:",cost(pre+(4,1),y,T))
