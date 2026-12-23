# cross-check: coefficients of W/T0 from om.py (tree variable) against ser.py (direct series)
from ser import *; import om
from fractions import Fraction as F
S=7; K=14
V,L=om.build(S); V1=om.shift(V,S); X=[om.pa(a,b,F(-1)) for a,b in zip(V1,V)]
P=[om.pa([F(1)],V[0])]+V[1:]; VP2=om.sm(V,om.sm(P,P,S),S)
f=[[F(0)]+e for e in om.sexp(L,S)]; X2=om.sm(X,X,S)
A=[om.divw1(a) for a in om.sm(f,X2[1:]+[[]],S)]; Bp=om.sm(V,X2,S)
U=[om.pa(om.pa(a,b,F(-1,2)),c,F(-1,2)) for a,b,c in zip(VP2,A,Bp)]
w=[F(0)]+[F(k**k,factorial(k)) for k in range(1,K+1)]
def ev(poly):
    r=[F(0)]*(K+1); pw=[F(1)]+[F(0)]*K
    for x in poly:
        r=[a+x*b for a,b in zip(r,pw)]
        pw=[sum(pw[i]*w[k-i] for i in range(k+1)) for k in range(K+1)]
    return r
Us=[ev(U[s]) for s in range(S)]
B=K*K//2+6*K+80; Y,e,g,c,T=setup(K,B); u=[e[k]-1 for k in range(K+1)]
v=[u[k]*T[k] for k in range(K+1)]; x=[u[k]**2*T[k] for k in range(K+1)]
p=add(one(K),v); H=add(sc(2,mul(v,mul(p,p))),sc(-1,mul(add(T,v),mul(x,x))))
ok=True
for k in range(1,K+1):
    co=unpack(H[k],B)+[0]*(K+S+5)
    for s in range(S): ok&= F(co[k+s],2*factorial(k))==Us[s][k]
    ok&= all(q==0 for q in co[:k])
print('agree for k<=%d, surplus<%d:'%(K,S),ok)
