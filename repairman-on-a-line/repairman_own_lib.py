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
