import sys; sys.path.insert(0,'code')
from ftw_m3 import *
d=D(3); num,den=sp.fraction(sp.factor(sp.diff(d,p))); s=sp.symbols('s',positive=True)
print("num factors:",[ (sp.degree(f,q),e) for f,e in sp.factor_list(num)[1]])
f=sp.expand(sp.cancel(sp.together(num.subs(q,1/(1+s)))*(1+s)**sp.degree(num,q)))
P=sp.Poly(f,l,p,s)
pos=[(m,c) for m,c in P.terms() if c>0]; print("positive terms (l,p,s exps):",pos)
mn=min(m[0] for m,c in P.terms()); print("low order terms:",sorted([(m,c) for m,c in P.terms() if m[0]<=mn+3 and m[2]<=3])[:40])
