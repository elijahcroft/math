# own check of both queue examples: moments, J, and the two bounds of the theorem at arrival rate L
from fractions import Fraction as F
def g(X,x): return sum(w*max(a-x,F(0)) for a,w in X)
def J(X):                                   # integral of g^2; g is linear between atoms, so Simpson is exact
    pts=sorted({F(0)}|{a for a,_ in X}); t=F(0)
    for l,r in zip(pts,pts[1:]): m=(l+r)/2; t+=(r-l)/6*(g(X,l)**2+4*g(X,m)**2+g(X,r)**2)
    return t
mom=lambda X,k: sum(w*a**k for a,w in X)
f=lambda s:[F(x) for x in s.split()]
P={'A':(list(zip(f('0 1 3'),f('1/6 1/3 1/2'))),list(zip(f('0 1/2 3/2 11/4 13/4 9/2'),f('131/2145 233/660 3/350 404/825 5828/75075 1/100')))),
   'B':(list(zip(f('0 3 5'),f('1/20 1/2 9/20'))),list(zip(f('1 4 6'),f('3/20 3/4 1/10'))))}
for n,(D,G) in P.items():
    assert all(mom(D,k)==mom(G,k) for k in range(5)) and mom(D,0)==1 and all(w>0 for _,w in D+G)
    L=F(1,10**6); BD=max(a for a,_ in D); BG=max(a for a,_ in G); jd,jg=J(D),J(G)
    assert L*max(BD,BG)<=F(1,1000)
    up=L**2*jd/2+7*L**3*BD**4; lo=(1-4*L*BG)*L**2*jg/2
    print(n,'moments',[str(mom(D,k)) for k in range(1,5)],'J',jd,jg,'extra %.4f%%'%float(100*(jg/jd-1)),'D* wait at most %.6e, other wait at least %.6e'%(up,lo),'proved larger:',lo>up,'critical rate',(jg-jd)/(4*BG*jg+14*BD**4))
