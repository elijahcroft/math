import sympy as sp
def U1(m1,a1,m2,a2):
    # customer i: service rate mi, activity end rate ai. states: aa, sa, as, sw, ws ; returns P(1 active)
    st=['aa','sa','as','sw','ws']; P=sp.symbols('p0:5'); T={}
    def t(x,y,r): T[(x,y)]=T.get((x,y),0)+r
    t('aa','sa',a1); t('aa','as',a2); t('sa','aa',m1); t('sa','sw',a2); t('as','aa',m2); t('as','ws',a1)
    t('sw','as',m1); t('ws','sa',m2)
    eq=[]
    for i,s in enumerate(st):
        eq.append(sum(T.get((x,s),0)*P[j] for j,x in enumerate(st))-sum(T.get((s,x),0) for x in st)*P[i])
    sol=sp.solve(eq[:4]+[sum(P)-1],P,dict=True)[0]
    return sp.factor(sol[P[0]]+sol[P[2]])
m,M,a,b=sp.symbols('m M a b',positive=True)
U10=U1(m,a,M,b); U01=U1(M,b,m,a); U11=U1(m,a,m,a); U00=U1(M,b,M,b)
A=sp.factor(sp.numer(sp.together(U01-U11))); B=sp.factor(sp.numer(sp.together(U10-U00)))
print("U01-U11 num:",A); print("den",sp.factor(sp.denom(sp.together(U01-U11))))
print("U10-U00 num:",B); print("den",sp.factor(sp.denom(sp.together(U10-U00))))
