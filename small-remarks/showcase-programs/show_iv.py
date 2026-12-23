# Rigorous (interval arithmetic) sign of the payoff of the equilibrium player in Game II.2 (Bayon et al. 2504.08822)
# payoff*(n-1) = n*P(win) + P(all scores 0) - 1.  Others: one player with threshold x0, n-2 players with threshold y0 (rational).
from mpmath import iv, mp, mpf
from fractions import Fraction as F
from math import comb
import sys
iv.dps=60; mp.dps=60
def poly_mul(p,q):
    r=[iv.mpf(0)]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q): r[i+j]+=a*b
    return r
def I(q): return iv.mpf(q.numerator)/iv.mpf(q.denominator)
def run(n,x0,y0):
    f=lambda u: (1-mp.e**u*(1-u))**(n-1)*(1+(n-1)*mp.e**u)-1
    lo,hi=mpf(0),mpf(1)
    for _ in range(170):
        m=(lo+hi)/2
        if f(m)<0: lo=m
        else: hi=m
    d=mpf(10)**-45; lo-=d; hi+=d
    fi=lambda u:(1-iv.exp(u)*(1-u))**(n-1)*(1+(n-1)*iv.exp(u))-1
    assert fi(iv.mpf(lo)).b<0<fi(iv.mpf(hi)).a          # certified bracket (left side is increasing in u)
    b=iv.mpf([lo,hi]); x=I(x0); y=I(y0)
    assert x.b<b.a and b.b<y.a                            # order x0 < beta < y0
    E=iv.exp
    # with s=1-t: F_u(t)=1-e^u s for t>=u, constant 1-e^u(1-u) for t<u
    A=[iv.mpf(1),-E(x)]; B=[iv.mpf(1),-E(y)]; pb=1-E(b)*(1-b); py=1-E(y)*(1-y); px=1-E(x)*(1-x)
    def integ(p,s0,s1): return sum((c*(s1**(k+1)-s0**(k+1))/(k+1) for k,c in enumerate(p)),iv.mpf(0))
    pw=[iv.mpf(1)]
    for _ in range(n-2): pw=poly_mul(pw,B)
    J=integ(poly_mul(pw,A),iv.mpf(0),1-y)+py**(n-2)*integ(A,1-y,1-b)
    v=n*E(b)*J+pb*px*py**(n-2)-1
    return b,v
for n,x0,y0 in ((6,F(8268,10000)-F(4,1000),F(8272,10000)),(7,F(823,1000),F(8455,10000)),(8,F(818,1000),F(86,100)),(10,F(81,100),F(88,100)),(24,F(77,100),F(939,1000))):
    b,v=run(n,x0,y0); print(n,"beta in",mp.nstr(mpf(b.a),12),"payoff*(n-1) in [",mp.nstr(mpf(v.a),12),",",mp.nstr(mpf(v.b),12),"]","NEGATIVE (certified)" if v.b<0 else "positive" if v.a>0 else "?")
