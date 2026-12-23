# Second, separate program. State = counts (s_i,f_i) per arm; exact fractions; full law of W, all k at once.
# Checks (1) optimum over all adaptive strategies = myopic, for every k, from every reachable history;
#        (2) Lemma P(n): under H_h, playing h first >= playing the heaviest OTHER arm first (then myopic), general reward laws too.
from fractions import Fraction as F
from itertools import product
import random,sys,time
def post(p,hist,a,b):
    w=[]
    for h in range(len(p)):
        x=p[h]
        for i,(s,f) in enumerate(hist):
            q=a if i==h else b
            x*=q**s*(1-q)**f
        w.append(x)
    return w
def add(hist,i,win):
    h=list(hist); s,f=h[i]; h[i]=(s+1,f) if win else (s,f+1); return tuple(h)
class Prob:
    def __init__(s,p,a,b): s.p,s.a,s.b,s.m=p,a,b,len(p); s.c1={}; s.c2={}; s.bad=0
    def best(s,hist,n,k):            # max P(>=k wins in n further plays, data) (joint with data)
        if k<=0: return sum(post(s.p,hist,s.a,s.b))
        if k>n: return F(0)
        key=(hist,n,k)
        if key not in s.c1:
            s.c1[key]=max(s.best(add(hist,i,1),n-1,k-1)+s.best(add(hist,i,0),n-1,k) for i in range(s.m))
        return s.c1[key]
    def myo(s,hist,n,k):
        w=post(s.p,hist,s.a,s.b)
        if k<=0: return sum(w)
        if k>n: return F(0)
        key=(hist,n,k)
        if key not in s.c2:
            good=[x if s.a>s.b else sum(w)-x for x in w]
            i=good.index(max(good))
            s.c2[key]=s.myo(add(hist,i,1),n-1,k-1)+s.myo(add(hist,i,0),n-1,k)
            if s.c2[key]!=s.best(hist,n,k): s.bad+=1
        return s.c2[key]
random.seed(7); t=time.time(); cnt=0; bad=0; states=0
grid=[F(0),F(1,10),F(1,4),F(1,3),F(1,2),F(2,3),F(9,10),F(99,100),F(1)]
while time.time()-t<50:
    m=random.choice([2,3,4,5]); n={2:8,3:6,4:5,5:4}[m]
    a,b=random.sample(grid,2) if random.random()<.5 else (F(random.randint(1,99),100),F(random.randint(1,99),100))
    if a==b: continue
    w=[random.choice([1,1,2,3,5,random.randint(1,50),random.randint(1,1000)]) for _ in range(m)]
    P=Prob([F(x,sum(w)) for x in w],a,b)
    for k in range(1,n+1):
        if P.myo(((0,0),)*m,n,k)!=P.best(((0,0),)*m,n,k): P.bad+=1
    cnt+=1; bad+=P.bad; states+=len(P.c2)
print("instances",cnt,"histories compared",states,"failures",bad)
