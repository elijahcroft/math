# the 4-place example: exact solution of the first-step equations as polynomials in r (common denominator D),
# places a, a', b, c; a and a' play the same role, so a set of mutants is (m, b, c), m = how many of a, a' are mutants
import sympy as sp
r=sp.symbols('r')
F=sp.Rational; B=F(1,100); G=F(1,300)
W=[[0,0,1,0],[0,0,1,0],[0,0,1-B,B],[G,G,0,1-2*G]]
def key(S): return ((S&1)+(S>>1&1), S>>2&1, S>>3&1)
states=[(m,b,c) for m in range(3) for b in range(2) for c in range(2)]
inner=[s for s in states if s not in((0,0,0),(2,1,1))]
rep={}
for S in range(16): rep.setdefault(key(S),S)
idx={s:i for i,s in enumerate(inner)}
M=sp.zeros(10,10); v=sp.zeros(10,1)
for s in inner:
    S=rep[s]; i=idx[s]
    for x in range(4):
        for y in range(4):
            if W[x][y]!=0 and (S>>x&1)!=(S>>y&1):
                c=(r if S>>x&1 else 1)*W[x][y]; t=key(S^(1<<y)); M[i,i]+=c
                if t in idx: M[i,idx[t]]-=c
                elif t==(2,1,1): v[i]+=c
from sympy.polys.matrices import DomainMatrix
dM=DomainMatrix.from_Matrix(M).convert_to(sp.QQ.frac_field(r)); dv=DomainMatrix.from_Matrix(v).convert_to(sp.QQ.frac_field(r))
sol=dM.lu_solve(dv).to_Matrix()
f={s:sp.together(sol[idx[s]]) for s in inner}
D=1
for s in inner: D=sp.lcm(D,sp.denom(sp.cancel(f[s])))
P={s:sp.Poly(sp.cancel(f[s]*D),r) for s in inner}; D=sp.Poly(D,r)
from math import gcd
def coeffs(p): return [sp.Rational(c) for c in p.all_coeffs()]
L=1
for p in list(P.values())+[D]:
    for c in coeffs(p): L=sp.ilcm(L,c.q)
P={s:p*L for s,p in P.items()}; D=D*L
g=0
for p in list(P.values())+[D]:
    for c in coeffs(p): g=sp.igcd(g,c)
P={s:sp.Poly(p/g,r) for s,p in P.items()}; D=sp.Poly(D/g,r)
P[(0,0,0)]=sp.Poly(0,r); P[(2,1,1)]=D
if __name__=='__main__':
    print('D',D.as_expr())
    for s in states: print(s,P[s].as_expr())
    T=[sum(W[x][y] for x in range(4)) for y in range(4)]; print('T',T)
    N=sp.Poly(sum((1-T[i])*P[key(1<<i)].as_expr() for i in range(4)),r); print('N',N.as_expr(), sp.factor(N.as_expr()))
    print('S(1/10000)',N.eval(F(1,10000))/D.eval(F(1,10000)))
