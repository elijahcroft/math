import sympy as sp
exec(open('closed2.py').read().split("print(sp.factor(P.subs(M,m))")[0])
at={M:1,m:1,b:a}
for X in (P,Q):
    print(sp.factor(-(sp.diff(X,M)/sp.diff(X,b)).subs(at)))
    # second derivative
    F=X.subs(m,1); Fx=sp.diff(F,M);Fy=sp.diff(F,b)
    y1=-Fx/Fy
    y2=-(sp.diff(F,M,2)+2*sp.diff(F,M,b)*y1+sp.diff(F,b,2)*y1**2)/Fy
    print(sp.factor(y2.subs({M:1,b:a})))
