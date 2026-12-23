import sys; sys.path.insert(0,'code')
from ftw_m3 import *
from ftw4 import w; from fractions import Fraction as F
d=D(3); dp=sp.factor(sp.diff(d,p)); num,den=sp.fraction(dp)
P=sp.Poly(num,l); lo=min(m[0] for m in P.monoms()); print("lowest power of lambda in numerator",lo, "coefficient:",sp.factor(P.coeff_monomial(l**lo)))
print("den at l=0:",sp.factor(den.subs(l,0)))
print("p=0:",sp.factor(num.subs(p,0)))
for lam,Q in ((F(1,50),F(9,10)),(F(1,20),F(9,10)),(F(1,100),F(1,2)),(F(1,20),F(1,2))):
    r=[]
    for pp in (F(1,100),F(1,20),F(1,10)):
        x=w(3,pp,lam,F(1),Q); r.append(x[4,4]-x[3,3])
    print("m=3 lam",lam,"q",Q,"D(1/20)-D(1/100) =",float(r[1]-r[0]),"D(1/10)-D(1/20)",float(r[2]-r[1]))
