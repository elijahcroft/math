# Own check. 9 locations, intruder uniform, partition = how many sensors at each used location.
# A sensor at the intruder's location fires with PD, any other with PF, independently. Best guess = most likely location.
# P(correct) = (1/9) * sum over readings of max over locations of P(reading | intruder there).
from fractions import Fraction as F
from itertools import product
from math import comb
def parts(n,m):
    if n==0: yield (); return
    for k in range(min(n,m),0,-1):
        for r in parts(n-k,k): yield (k,)+r
def pc(p,N,D,Q):
    # reading: a_i alarms out of p_i at location i; ratio location i / no sensor there = (D/Q)^a ((1-D)/(1-Q))^(p-a)
    base=[[comb(m,a)*Q**a*(1-Q)**(m-a) for a in range(m+1)] for m in p]; rat=[[(D/Q)**a*((1-D)/(1-Q))**(m-a) for a in range(m+1)] for m in p]
    # distribution of max ratio over sensor locations, (empty location has ratio 1 if there is one)
    vals=sorted({r for row in rat for r in row}|{F(1)}); empty=len(p)<N; tot=F(0)
    # expected max of independent things = sum over values v of v*P(max=v)
    prev=F(0)
    for v in vals:
        c=F(1)
        for b,r in zip(base,rat): c*=sum(x for x,y in zip(b,r) if y<=v)
        if empty and v<1: c=F(0)
        tot+=v*(c-prev); prev=c
    return tot/N
for D,Q in ((F(1,3),F(1,5)),(F(79,80),F(5,16))):
    r=sorted(((pc(p,9,D,Q),p) for p in parts(9,9)),reverse=True); print('PD',D,'PF',Q,'best',r[0][1],r[0][0],float(r[0][0]),'next',r[1][1],'margin',r[0][0]-r[1][0])
