# exact rational checks of the algebra used in the barrier proof (Fractions only)
from fractions import Fraction as F
import random
random.seed(1); bad=0; cnt=0; tight=F(10**9)
for _ in range(200000):
    c=F(random.randint(1,1999),1000); mc=1-c*c/4
    K=F(random.randint(1,800),300)                 # K<=8/3 ; kappa*mc <= K(1-mc)
    kap=K*(1-mc)/mc
    # choose r=sqrt(1-m)/c rational, r in [1/2, 1/c)
    a=F(random.randint(0,999),1000); r=F(1,2)+a*(1/c-F(1,2)); m=1-c*c*r*r
    n=F(random.randint(1,999),1000)
    j=kap*m/(2*c*c)
    assert 0<=j<=F(1,3)
    # (A) derivative of G=q/c - r s, s=1-n, on G=0, computed from the raw system
    s=1-n; q=c*r*s
    dq=q*q-c*q+(1-n)*(1-m); dn=-q*n; dm=kap/c*m*(1-m)*n
    dr=-dm/(2*c*c*r)       # r^2=(1-m)/c^2
    dG=dq/c-dr*s+r*dn      # s'=-n'
    n0=(2*r-1)/(2*r-j)
    assert dG== -c*r*s*(2*r-j)*(n-n0)              # claimed identity (factor c because y, not Y=cy)
    assert 0<=n0<1
    # (B) derivative of H=n-n0(r) on H=0 with q>=c r s
    n=n0; s=1-n
    if n>0:
        dm=kap/c*m*(1-m)*n; dr=-dm/(2*c*c*r)
        assert dr==-c*j*r*n
        jr=-2*c*c*r*kap/(2*c*c)       # dj/dr, m=1-c^2 r^2
        n0r=(2*(1-j)+jr*(2*r-1))/(2*r-j)**2
        # numeric check of n0r through exact difference quotient sign is done below
        for q in (c*r*s, c*r*s*F(3,2)):
            dH=-q*n-n0r*dr
            if not dH<0: bad+=1
        tight=min(tight,(q*n+n0r*dr)/n)
    cnt+=1
print('cases',cnt,'violations',bad,'smallest margin',float(tight))
# derivative formula n0r against central differences
import math
def n0f(r,c,kap): m=1-c*c*r*r; j=kap*m/(2*c*c); return (2*r-1)/(2*r-j)
c=.7;kap=.3;r=.9;h=1e-5;m=1-c*c*r*r;j=kap*m/(2*c*c);jr=-r*kap
print((n0f(r+h,c,kap)-n0f(r-h,c,kap))/(2*h),(2*(1-j)+jr*(2*r-1))/(2*r-j)**2)
