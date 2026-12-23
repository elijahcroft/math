# Exact test of Theorem B: if c''(n) >= lam*ce*max(1,mu1/mu2) for all n then for the uniformised recursion
# (U >= lam+(M+1)(mu1+mu2)) every V_n satisfies C1, SM, C2, G: (1+mu2/mu1)D12>=D22, UC, at ALL states of the truncated space.
# Also a control group with the condition violated, to show the test can fail.
import random
from fractions import Fraction as F
from exact_fh import recursion, second
random.seed(7)
def one(M,cond,nmax=12):
    lam=F(random.randint(1,40),random.randint(1,10)); mu1=F(random.randint(1,40),random.randint(1,20)); mu2=F(random.randint(1,40),random.randint(1,20))
    kappa=F(random.randint(1,10),random.randint(1,5))
    mx=max(F(1),mu1/mu2)
    cemax=kappa/(lam*mx)
    ce=cemax*F(random.randint(1,20),20) if cond else cemax*random.randint(3,60)
    extra=sorted(F(random.randint(0,5)) for _ in range(M))  # extra convex part (nondecreasing increments)
    s=F(random.randint(0,5))
    inc=[s+kappa*n+extra[n] for n in range(M)]   # c'(n); c''(n)=kappa+extra'' >= kappa
    cost=[F(0)]
    for t in inc: cost.append(cost[-1]+t)
    U=lam+(M+1)*(mu1+mu2)+F(random.randint(0,3))
    out=recursion(lam,mu1,mu2,ce,cost,U,M,nmax)
    rho=1+mu2/mu1; bad=set()
    for n in range(1,nmax+1):
        V=out[n]
        for a in range(M+1):
            for b in range(M+1-a):
                if a+b+2>M: continue
                D11,D12,D22=second(V,(a,b))
                if D11<0: bad.add('C1')
                if D12<0: bad.add('SM')
                if D22<0: bad.add('C2')
                if rho*D12<D22: bad.add('G')
                if D11<D12: bad.add('UC')
    return bad
tot=0
for i in range(400):
    b=one(random.choice([5,6,7,8]),True); tot+=1
    assert not b,b
print('condition satisfied:',tot,'random exact instances, 12 steps each, all states: no violation of C1,SM,C2,G,UC')
from collections import Counter
c=Counter()
def control(M,nmax=14):
    lam=F(random.randint(5,60)); mu1=F(1,random.randint(5,200)); mu2=F(1,random.randint(2,40)); ce=F(random.randint(1,40),40)
    S=random.randint(0,3); cost=[F(max(n-S,0)) for n in range(M+1)]
    U=lam+(M+1)*(mu1+mu2)
    out=recursion(lam,mu1,mu2,ce,cost,U,M,nmax); rho=1+mu2/mu1; bad=set()
    for n in range(1,nmax+1):
        V=out[n]
        for a in range(M+1):
            for b in range(M+1-a):
                if a+b+2+n>M: continue      # states that cannot feel the truncation
                D11,D12,D22=second(V,(a,b))
                if D11<0: bad.add('C1')
                if D12<0: bad.add('SM')
                if D22<0: bad.add('C2')
                if rho*D12<D22: bad.add('G')
                if D11<D12: bad.add('UC')
    return bad
for i in range(150):
    for k in control(18): c[k]+=1
print('control: cost (n-S)^+, large lam/mu (condition violated), 150 instances, states away from the truncation: instances with a violation, by property:',dict(c))
