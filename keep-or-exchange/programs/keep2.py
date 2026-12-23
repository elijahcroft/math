# every line of the uniqueness proof (notation of the write-up: b<a, d=a-b, player A has a, player B has b, P=prod of others)
from fractions import Fraction as F
import random, sys
from keep_lib import pmul, integ, ev
def pieces(ts,lo,hi):  # product of F_t over ts as polynomials on pieces of [lo,hi]
    cut=sorted({lo,hi}|{t for t in ts if lo<t<hi})
    for x,y in zip(cut,cut[1:]):
        p=[F(1)]
        for t in ts: p=pmul(p,[F(0),t] if y<=t else [-t,1+t])
        yield x,y,p
I=lambda ts,lo,hi,m=[F(1)]: sum((integ(pmul(p,m),x,y) for x,y,p in pieces(ts,lo,hi)),F(0))
Fv=lambda t,x: t*x+max(x-t,F(0))
def Pv(o,x):
    r=F(1)
    for t in o: r*=Fv(t,x)
    return r
rnd=random.Random(int(sys.argv[1])); N=int(sys.argv[2]); c=0; used=0
for _ in range(N):
    n=rnd.randint(2,6); D=rnd.choice([7,20,97])
    b,a=sorted((F(rnd.randint((D+1)//2,D-1),D),F(rnd.randint((D+1)//2,D-1),D)))
    if a==b: continue
    o=[F(rnd.randint(1,D-1),D) for _ in range(n-2)]; d=a-b; x0=b/(1-d)
    c+=1
    assert b<=x0<=a and x0>=F(1,2)
    # e_X = G_X(own threshold)-int G_X ; G_A=F_b P, G_B=F_a P
    eA=Fv(b,a)*Pv(o,a)-I([b]+o,F(0),F(1)); eB=Fv(a,b)*Pv(o,b)-I([a]+o,F(0),F(1))
    diff=I([b]+o,F(0),F(1))-I([a]+o,F(0),F(1))        # int (F_b-F_a)P
    assert eB-eA==diff-(a*b*(Pv(o,a)-Pv(o,b))+d*Pv(o,a))       # identity behind (1)
    J=I(o,x0,F(1),[F(1),F(-1)])                                    # int_{x0}^1 (1-x)P
    assert diff<=d*J                                              # (2)
    for x in (x0,a,(a+1)/2,(x0+a)/2,F(1)): assert (1-x)*Fv(b,a)<=Fv(b,x)   # (3)
    assert J*Fv(b,a)<=I([b]+o,x0,F(1))<I([b]+o,F(0),F(1))        # (4)
    if eA>=0: used+=1; assert eB<eA                               # so eA=eB=0 is impossible
print("instances",c,"with eA>=0",used,"all steps hold")
