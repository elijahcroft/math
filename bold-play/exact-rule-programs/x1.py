# exact check: fair casino, r>1: deviation family beats bold
from fractions import Fraction as Fr
def Vbounds(g, r, a, w, depth=60):
    """two-sided exact bounds for bold value from fortune g (definition only)"""
    A=1+a; p=A/(1+r); q=1-w
    lo=Fr(0); c=Fr(1)
    for _ in range(depth):
        if g>=1: return lo+c, lo+c
        if g<=0: return lo, lo
        if g<p: c*=w; g=g/p
        else: lo+=c*w; c*=q; g=(g/p-1)/r
    # remaining mass c times V(g) in [0, min(1,g/A)]  (supermartingale bound, fair or subfair)
    return lo, lo+c*min(Fr(1), g/A)
def test(r,a,j,m,w=None):
    r=Fr(r);a=Fr(a); A=1+a; p=A/(1+r)
    if w is None: w=1/(1+r)
    q=1-w
    assert p+p**(m+1)<1 and p*(1+r*p**j*(1+p**m))<1
    u=p*(1+r*p**j); v=p**(j+m+1); f=p*(u+r*v)
    s=p*(u-v)   # stake: (f+rs)/A=u, (f-s)/A=v
    assert 0<s<=f and (f+r*s)/A==u and (f-s)/A==v and f<1
    dev_lo = w*Vbounds(u,r,a,w)[0]+q*Vbounds(v,r,a,w)[0]
    bold_hi= Vbounds(f,r,a,w)[1]
    return float(f), float(s), float(dev_lo), float(bold_hi), dev_lo>bold_hi
for (r,a) in [("6/5","1/2"),("11/10","3/10"),("13/10","1"),("5/4","1/8"),("21/20","1/50"),("7/5","1/5"),("3/2","7/5"),("2","1/100"),("101/100","1")]:
    for (j,m) in [(1,1),(2,1),(2,3),(3,6),(4,12),(6,30)]:
        try:
            res=test(r,a,j,m); print(r,a,j,m,res); break
        except AssertionError: continue
