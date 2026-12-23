import sympy as sp, random
m,M,a,b,s=sp.symbols('m M a b s',positive=True)
P=sp.sympify("2*M**2*a**3 + M**2*a**2*b + 3*M**2*a**2*m + M**2*a*m**2 + 2*M*a**4 + M*a**3*b + 3*M*a**3*m - M*a**2*b**2 - M*a**2*b*m + M*a**2*m**2 - 2*M*a*b**2*m - 2*M*a*b*m**2 - M*b**2*m**2 - M*b*m**3 - a**3*b*m - a**2*b**2*m - 2*a**2*b*m**2 - a*b**2*m**2 - a*b*m**3",locals=dict(m=m,M=M,a=a,b=b))
Q=sp.sympify("M**3*a*b + M**3*a*m + M**2*a**2*b + M**2*a**2*m + 2*M**2*a*b**2 + 2*M**2*a*b*m - M**2*b**2*m - M**2*b*m**2 + M*a**2*b**2 + 2*M*a**2*b*m + M*a*b**3 + M*a*b**2*m - 3*M*b**3*m - 3*M*b**2*m**2 + a**2*b**2*m - a*b**3*m - a*b**2*m**2 - 2*b**4*m - 2*b**3*m**2",locals=dict(m=m,M=M,a=a,b=b))
print(sp.factor(P.subs(M,m)),'|',sp.factor(Q.subs(M,m)))
# Q-P related: compare
print(sp.factor(sp.resultant(P.subs(m,1),Q.subs(m,1),b)))
fP=sp.lambdify((m,M,a,b),P); fQ=sp.lambdify((m,M,a,b),Q)
random.seed(1); bad=0
for _ in range(400000):
    x=[10**random.uniform(-3,3) for _ in range(3)]
    MM=1+x[0]; aa=x[1]; bb=aa*MM*10**random.uniform(-1.5,1.5)
    if fP(1,MM,aa,bb)>0 and fQ(1,MM,aa,bb)<0: bad+=1
print("bad",bad)
