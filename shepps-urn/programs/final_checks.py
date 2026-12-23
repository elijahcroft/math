import math, numpy as np
from fractions import Fraction as Fr
from functools import lru_cache
from math import comb,exp,sqrt,erfc,pi
C=lambda n,k: comb(n,k) if 0<=k<=n else 0
# (1) ruin bound: P(S hits -b before d+1) <= H_b (d+2b+1)/((m+b+1)(1-e^{-2b^2/N})), exact probabilities
bad=0;n=0;tight=0
for p in range(2,16):
    for d in range(0,6):
        for b in range(1,9):
            m=p+d;N=m+p
            @lru_cache(None)
            def pr(M,P):
                S=M-P
                if S==-b: return Fr(1)
                if S==d+1 or M+P==0: return Fr(0)
                r=Fr(0)
                if P: r+=Fr(P,M+P)*pr(M,P-1)
                if M: r+=Fr(M,M+P)*pr(M-1,P)
                return r
            H=Fr(C(N,p-b),C(N,p)); ub=float(H*(d+2*b+1)/(m+b+1))/(1-exp(-2*b*b/N)); n+=1
            x=float(pr(m,p)); bad+= x>ub*(1+1e-12); tight=max(tight,x/ub if ub else 0)
print('ruin bound cases',n,'fail',bad,'tightest ratio %.3f'%tight)
# (2) T3 with e^{-2b^2/N} on the table
rows=[l.split() for l in open('t20000.txt').read().split('\n')[1:] if l]
lg=math.lgamma; bad=0
for r in rows:
    p,m,v,k=int(r[0]),int(r[1]),float(r[2]),int(r[4]);d=m-p;N=m+p;b=k-d-1 # G=0 at b, so T3 must fail for this b (and all smaller)
    for bb in range(max(1,b-3),b+1):
        if bb<=p: bad+= v>exp(lg(p+1)+lg(m+1)-lg(p-bb+1)-lg(m+bb+1))*(d+2*bb+1)*(bb+1+sqrt(p))/((m+bb+1)*(1-exp(-2*bb*bb/N)))
        else: bad+= v>0
print('T3 final form violations',bad)
# (3) continuous: psi<=Q1 on a grid, psi(0,u)=q(u), for (u,b) satisfying the stop condition with equality
al=0.8399236756923727
h=lambda z: sqrt(pi/2)*exp(z*z/2)*erfc(-z/sqrt(2)) if z>-30 else (1/-z)*(1-1/z**2+3/z**4)
F=lambda z:(1-al*al)*h(z); q=lambda z:F(z)-z; dq=lambda z:z*F(z)-al*al
w=0
for b in (1.5,1.75,2.0,2.5,3.0):
    lo,hi=0,al
    for _ in range(90):
        e=(lo+hi)/2;u=al-e
        if (-dq(u)/(2*b)+(q(u) if e>1e-6 else al*e*e))*exp(2*b*(b+u))<=2*b: lo=e
        else: hi=e
    u=al-lo; qu=q(u) if lo>1e-5 else al*lo*lo; g=-dq(u) if lo>1e-5 else 2*al*lo
    A1=(g/(2*b)+qu)/2;A2=(g/(2*b)-qu)/2; mx=-1e9;arg=None
    for s in np.concatenate([np.linspace(0,3,61),np.linspace(3.5,40,40)]):
        for W in np.linspace(-b*(1+s),3*(1+s),1500):
            psi=A1*exp(2*b*(u-W)-2*b*b*s)-A2*exp(-2*b*(u-W)-2*b*b*s)
            Q=q(W/sqrt(1+s))/sqrt(1+s)
            if psi-Q>mx: mx=psi-Q;arg=(s,W)
    print('b',b,'alpha-u %.3e'%lo,'A2>0',A2>0,'max(psi-Q1)=%.2e'%mx,'at',arg)
