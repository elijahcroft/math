import sympy as sp
from math import comb
N=6
x=sp.symbols('x1:%d'%(N+2))
v=[sp.Integer(1)]
for i in range(N+1): v.append(sp.expand(v[-1]*x[i]))
g=[None]*(N+2); a=[sp.Integer(0)]*(N+2)
for n in range(1,N+2):
    g[n]=sp.expand(1-sum(comb(n-1,k-1)*g[k]*v[k]**(n-k) for k in range(1,n)))
    a[n]=sp.expand(sum(n*k*comb(n-1,k-1)*g[k]*v[k]**(n-k) for k in range(1,n+1)))
def bern(poly, vars):
    # Bernstein coefficients on the cube: returns min coefficient
    P=sp.Poly(poly,*vars); degs=[P.degree(vv) for vv in vars]
    # convert variable by variable: monomial x^i = sum_j>=i C(j,i)/C(d,i) B_{j,d}
    from itertools import product
    coeffs={m:c for m,c in P.terms()}
    for idx,d in enumerate(degs):
        new={}
        for m,c in coeffs.items():
            i=m[idx]
            for j in range(i,d+1):
                mm=m[:idx]+(j,)+m[idx+1:]
                new[mm]=new.get(mm,0)+c*sp.Rational(comb(j,i),comb(d,i))
        coeffs=new
    return degs,min(coeffs.values()),sum(1 for c in coeffs.values() if c<0),len(coeffs)
for n in range(1,N+1):
    D=sp.expand(a[n+1]-2*a[n]+a[n-1])
    vars=x[:n]
    print(n, sp.factor(D) if n<=3 else '', bern(D,vars))
