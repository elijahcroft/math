import sympy as sp
exec(open('closed2.py').read().split("print(sp.factor(P.subs(M,m))")[0])
for name,bs in [("a(M+a)/(m+a)",a*(M+a)/(m+a)),("a(M+2a+..)",a*(M+2*a)/(m+2*a)),("a M(..)",a*(2*M+a)/(2*m+a))]:
    for nm,X in (("P",P),("Q",Q)):
        n,d=sp.fraction(sp.together(sp.expand(X.subs(b,bs)).subs(M,m+s)))
        n=sp.factor(n); 
        po=sp.Poly(sp.expand(n),s,a,m); c=po.coeffs()
        print(name,nm,"pos" if min(c)>=0 else "neg" if max(c)<=0 else "mixed",sp.factor(n) if len(c)<40 else len(c), "den",sp.factor(d))
