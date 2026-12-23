from fractions import Fraction as F
D=[(F(0),F(1,6)),(F(1),F(1,3)),(F(3),F(1,2))]
G=[(F(0),F(131,2145)),(F(1,2),F(233,660)),(F(3,2),F(3,350)),(F(11,4),F(404,825)),(F(13,4),F(5828,75075)),(F(9,2),F(1,100))]
for n,X in (('D*',D),('F',G)):
    print(n,'total',sum(p for a,p in X),'all weights positive',all(p>0 for a,p in X),'moments',[str(sum(p*a**k for a,p in X)) for k in range(1,6)])
def J(X,k):                                     # exact integral of (E(X-x)^+)^k: piecewise linear between atoms
    pts=sorted({F(0)}|{a for a,p in X}); s=F(0); e=lambda x:sum(p*(a-x) for a,p in X if a>x)
    for u,v in zip(pts,pts[1:]):
        A,B=e(u),e(v); s+=(v-u)*sum(A**i*B**(k-i) for i in range(k+1))/(k+1)
    return s
for k in (1,2,3): print('k',k,J(D,k),J(G,k),'ratio',float(J(G,k)/J(D,k)))
