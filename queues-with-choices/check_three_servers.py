# Conjecture 3.5 for k = 3, own derivation. Rates 1+u+v, 1+u, 1 (u, v >= 0), arrival rate lam = rho * (3+2u+v), fastest free server first.
# Claim: G = (2u+v)(1-beta)(b3-b4) - (1-b4)(b3-beta) > 0 unless u = v = 0.
import sympy as sp, time
r,u,v=sp.symbols('r u v'); m=[1+u+v,1+u,sp.Integer(1)]; lam=r*(3+2*u+v)
N=8; Q=sp.zeros(N,N)
for s in range(N):
    free=[i for i in range(3) if not s>>i&1]
    if free: Q[s,s|1<<free[0]]+=lam; Q[s,s]-=lam
    for i in range(3):
        if s>>i&1: Q[s,s^(1<<i)]+=m[i]; Q[s,s]-=m[i]
# stationary weights by the matrix-tree theorem: pi_s proportional to the minor of -Q without row and column s
def minor(s):
    idx=[i for i in range(N) if i!=s]; return sp.Poly((-Q).extract(idx,idx).det(method='berkowitz'),r,u,v)
t=time.time(); w=[minor(s) for s in range(N)]; tot=sum(w[1:],w[0]); num=w[7]
print("weights done %.0f s"%(time.time()-t), all(c>0 for x in w for c in x.coeffs()))
def erl(k):   # Erlang loss with offered load k r, as numerator, denominator
    a=k*r; return sp.Poly(a**k/sp.factorial(k),r,u,v),sp.Poly(sum(a**j/sp.factorial(j) for j in range(k+1)),r,u,v)
n3,d3=erl(3); n4,d4=erl(4); D=sp.Poly(2*u+v,r,u,v)
# multiply G by tot*d3*d4 (all positive)
G=D*(tot-num)*(n3*d4-n4*d3)-(d4-n4)*(n3*tot-num*d3)
c=G.terms(); neg=[x for x in c if x[1]<0]; free=[x for x in c if x[0][1]==0 and x[0][2]==0]
print("terms",len(c),"negative",len(neg),"terms without u and v",len(free),"in u alone",sum(x[0][2]==0 for x in c),"in v alone",sum(x[0][1]==0 for x in c),"%.0f s"%(time.time()-t))
print("content",sp.factor_list(G)[0], [ (str(f.as_expr())[:60],e) for f,e in sp.factor_list(G)[1]][:6])
# test against plain numbers
from fractions import Fraction as F
from check_servers import beta,erl as E
import random
rng=random.Random(2)
for _ in range(40):
    R,U,V=[F(rng.randint(1,30),rng.randint(1,30)) for _ in range(3)]; T=3+2*U+V
    b=beta([(1+U+V)/T,(1+U)/T,1/T],R); ev=lambda p: F(int(sp.Rational(p.eval({r:sp.Rational(R.numerator,R.denominator),u:sp.Rational(U.numerator,U.denominator),v:sp.Rational(V.numerator,V.denominator)})).p),int(sp.Rational(p.eval({r:sp.Rational(R.numerator,R.denominator),u:sp.Rational(U.numerator,U.denominator),v:sp.Rational(V.numerator,V.denominator)})).q))
    assert ev(num)/ev(tot)==b
    b3,b4=E(3,3*R),E(4,4*R); g=(2*U+V)*(1-b)*(b3-b4)-(1-b4)*(b3-b); assert g>0 and ev(G)==g*ev(tot)*ev(d3)*ev(d4)
print("40 exact number tests passed")
