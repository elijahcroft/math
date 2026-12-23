# Does the best skip-free continuation depend on the ORDER of the served prefix (same served set, same last client)?
import random
from fractions import Fraction as Fr
from core import *
rng=random.Random(5); found=0
for it in range(20000):
    # clients: 0=L1(-a1) 1=L2(-a2) 2=R1 3=R2 4=R3
    a1=rng.randint(1,9); a2=a1+rng.randint(1,9); r1=rng.randint(1,9); r2=r1+rng.randint(1,9); r3=r2+rng.randint(1,9)
    y=[Fr(-a1),Fr(-a2),Fr(r1),Fr(r2),Fr(r3)]; p=[Fr(rng.randint(1,10),10) for _ in range(5)]
    res=[]
    for pre in ((0,2,3),(2,0,3)):
        c1=cost_pair(pre+(1,4),y,p); c2=cost_pair(pre+(4,1),y,p); res.append((c1,c2))
    s=[(c1>c2)-(c1<c2) for c1,c2 in res]
    if s[0]*s[1]<0:
        allc={o:cost_pair(o,y,p) for o in __import__('itertools').permutations(range(5))}
        best=min(allc,key=allc.get)
        found+=1
        if found<=3: print('y',[int(v) for v in y],'p',[str(v) for v in p],'prefix L1 R1 R2: L2R3',res[0][0],'R3L2',res[0][1],'| prefix R1 L1 R2: L2R3',res[1][0],'R3L2',res[1][1],'best order',best)
print('instances with opposite preference',found,'of 20000')
