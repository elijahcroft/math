import sympy as sp
exec(open('closed2.py').read().split("print(sp.factor(P.subs(M,m))")[0])
P1=P.subs({m:1,M:1+s});Q1=Q.subs({m:1,M:1+s})
q,r=sp.pdiv(sp.Poly(Q1,b),sp.Poly(P1,b))
print("deg",r.degree())
c=[sp.factor(x) for x in r.all_coeffs()]
for x in c: print(x)
print("lead P",sp.factor(sp.Poly(P1,b).all_coeffs()))
print("pdiv q:",[sp.factor(x) for x in q.all_coeffs()])
r1,r0=r.all_coeffs()
T1=sp.expand(-r1/(a*s)); T0=sp.cancel(-r0/(a**2*s*(a+1)*(s+1)*(a+s+1)))
S=sp.Poly(sp.expand(sp.cancel(T1)+(a+1)*(a+1+s)*T0),a,s)
print("min coeff of T1+(a+1)(a+1+s)T0:",min(S.coeffs()),len(S.coeffs()))
print(sp.factor(P1.subs(b,a*(1+s))))
print(sp.factor(S.as_expr()))
# check identity
c2=(a+1)*(a*s+2*a+s+1)
print(sp.expand(-c2**3*Q1-q.as_expr()*P1-r.as_expr()))
