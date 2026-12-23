# Own exact test of the contact-shift theorem. T has a few values t with weights; no-contact chances are powers of a fraction, so everything is exact.
from fractions import Fraction as F
from itertools import product
import random
random.seed(11)
def reach_to(target,edges,n):                              # all i with a path to target
    A={target}; ch=True
    while ch:
        ch=False
        for i,j in edges:
            if j in A and i not in A: A.add(i); ch=True
    return A
def setup(n,law,a,g):                                      # per source: list of (weight, state per target): 2 = slow-rate edge, 1 = only at the high rate, 0 = none
    out=[]
    for st in product((0,1,2),repeat=n-1):
        w=F(0)
        for p,t in law:
            x=p
            for s in st: x*= (1-a**t) if s==2 else (a**t-g**t) if s==1 else g**t
            w+=x
        if w: out.append((w,st))
    return out
def joint(n,law,a,g):                                      # exact joint law of (X_slow, X_high) for person 0
    so=setup(n,law,a,g); T=[[j for j in range(n) if j!=i] for i in range(n)]; J={}
    for c in product(so,repeat=n-1):
        w=F(1); lo=[]; hi=[]
        for i,(p,st) in enumerate(c,1):
            w*=p
            for j,s in zip(T[i],st):
                if s==2: lo.append((i,j))
                if s>=1: hi.append((i,j))
        k=(len(reach_to(0,lo,n)),len(reach_to(0,hi,n))); J[k]=J.get(k,F(0))+w
    assert sum(J.values())==1; return J
def direct(n,law,a,g,pi):                                  # whole first epidemic by listing everything; second one from outbreak sizes in what is left
    so=setup(n,law,a,g); T=[[j for j in range(n) if j!=i] for i in range(n)]
    mu={}
    for k in range(1,n+1):
        s1=setup(k,law,a,a) if k>1 else [(F(1),())]; m=F(0)
        for c in product(s1,repeat=k):
            w=F(1); fw=[]
            for i,(p,st) in enumerate(c):
                w*=p
                for j,s in zip([j for j in range(k) if j!=i],st):
                    if s: fw.append((j,i))                 # reversed: outbreak from 0
            m+=w*len(reach_to(0,fw,k))
        mu[k]=m
    esc=tot=F(0)
    for c in product(so,repeat=n):
        w=F(1); hi=[]
        for i,(p,st) in enumerate(c):
            w*=p
            for j,s in zip(T[i],st):
                if s: hi.append((j,i))
        for mk in product((0,1),repeat=n):
            q=w
            for b in mk: q*= (1-pi) if b else pi
            I=set()
            for i in range(n):
                if mk[i]: I|=reach_to(i,hi,n)
            v=len(I); esc+=q*F(n-v,n)
            if v<n: tot+=q*F(n-v,n)*mu[n-v]
    return esc,tot
bad=0; cnt=dict(identity=0,monotone=0,compare=0)
def rl():
    k=random.choice((1,2,2)); ts=random.sample((1,2,3,5,8),k); ws=[random.randint(1,30) for _ in ts]; return [(F(w,sum(ws)),t) for w,t in zip(ws,ts)]
for _ in range(6):                                         # n = 2, 3: identity against direct listing
    n=random.choice((2,3)); law=rl(); a=F(random.randint(3,19),20); g=a*F(random.randint(2,19),20); pi=F(random.randint(1,19),20)
    J=joint(n,law,a,g); e,t=direct(n,law,a,g,pi); cnt['identity']+=1
    bad+= e!=sum(p*pi**h for (l,h),p in J.items()) or t!=sum(p*l*pi**h for (l,h),p in J.items())
for _ in range(40):
    n=random.choice((3,4)); law=rl(); a=F(random.randint(3,39),40); g=a*F(random.randint(2,39),40); J=joint(n,law,a,g)
    tail={d:[sum(p for (l,h),p in J.items() if h==d and l>=x)/sum(p for (l,h),p in J.items() if h==d) for x in range(1,n+1)] for d in range(1,n+1)}
    for d in range(1,n):
        cnt['monotone']+=1; bad+= any(u>v for u,v in zip(tail[d],tail[d+1]))
    for _ in range(5):                                     # same immune share: slow-rate first epidemic must leave the smaller second epidemic
        pi=F(random.randint(1,99),100); s=sum(p*pi**h for (l,h),p in J.items()); R=sum(p*l*pi**h for (l,h),p in J.items())
        lo,hi=F(0),F(1)
        for _ in range(60):
            m=(lo+hi)/2; m=F(int(m*2**64),2**64)
            if sum(p*m**l for (l,h),p in J.items())<s: lo=m
            else: hi=m
        cnt['compare']+=1; bad+= not sum(p*l*hi**l for (l,h),p in J.items())<R   # hi gives an upper bound for the slow-rate value
print(cnt,'failures',bad)
