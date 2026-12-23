# exact fractions, straight from the definition: (1) Theorem N family for random r>0, w; (2) excessivity on jump points for w<=1/2, r>1, both sides of V(1/r)=w/q
from fractions import Fraction as F
import random,time
from exact import bold,excess
rng=random.Random(7)
def thr(r,a,w,N=150):
    A=1+a;p=A/(1+r);q=1-w;k=0;g=1/r
    while g>=1: g*=p;k+=1
    lo,hi=bold(g,r,A,w,N); return lo/w**k,hi/w**k,w/q       # W(1/r) enclosure, w/q
t0=time.time();n=0;pos=neg=0
while time.time()-t0<40:
    r=F(rng.randint(30,400),100); a=r*F(rng.randint(1,30),rng.choice([31,60,200])); 
    A=1+a;p=A/(1+r);
    if p>=F(97,100): continue
    w=min(F(9,10),1/(1+r)*F(rng.randint(50,104),100)); q=1-w
    k=1
    while p*(1+p**k)>=1:k+=1
    m=1
    while p*(1+r*p**m*(1+p**k))>=1:m+=1
    if k+m>25: continue
    t1=p*(1+r*p**m);t2=p**(m+k+1);f=p*(t1+r*t2);s=p*(t1-t2)
    assert 0<s<=f<1 and (f+r*s)/A==t1 and (f-s)/A==t2
    N=m+k+45
    a1,b1=bold(t1,r,A,w,N);a2,b2=bold(t2,r,A,w,N);assert a1==b1 and a2==b2
    D=w*a1+q*a2;lo,hi=bold(f,r,A,w,N);Wl,Wh,x=thr(r,a,w,45)
    c=q*w**(m+k)
    # identity D-V(f)=c*(w-q*W): enclosures must overlap
    assert D-hi<=c*(w-q*Wl) and D-lo>=c*(w-q*Wh)
    n+=1
    if Wh<x: assert D>hi or hi-lo>F(1,10**6); pos+=(D>hi)
    if Wl>=x: assert not D>hi; neg+=1
print("family checked on",n,"parameter sets; bold beaten exactly in",pos,"; family does not beat bold (as predicted) in",neg)
tot={True:[0]*6,False:[0]*6}
while time.time()-t0<105:
    r=F(rng.randint(101,300),100);a=F(rng.randint(1,99),100)/r*F(rng.randint(1,10),10)
    if a>=r: continue
    w=1/(1+r)*F(rng.randint(40,100),100)
    lo,hi,x=thr(r,a,w,60)
    if hi<x: pred=False
    elif lo>=x: pred=True
    else: continue
    v,ok,eq,und,worst=excess(r,a,w,cap=50,pairs=400,N=35,rng=rng)
    T=tot[pred];T[0]+=1;T[1]+=v>0;T[2]+=v;T[3]+=ok;T[4]+=eq;T[5]+=und
    if v and pred: print("CONTRADICTION",r,a,w,worst)
print("r>1, predicted optimal -> [sets, sets with violation, violations, strict, ties, undecided]",tot)
