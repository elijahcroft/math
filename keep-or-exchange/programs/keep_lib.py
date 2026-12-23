from fractions import Fraction as F
def pmul(p,q):
    r=[F(0)]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q): r[i+j]+=x*y
    return r
ev=lambda p,x: sum(c*x**k for k,c in enumerate(p))
integ=lambda p,a,b: sum(c*(b**(k+1)-a**(k+1))/(k+1) for k,c in enumerate(p))
