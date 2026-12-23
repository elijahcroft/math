import sympy as sp, random
m,M,a,b,p=sp.symbols('m M a b p',positive=True); q=1-p
st=['wL','wH','LL','HL','LH','HH','aLL','aLH','aHH']  # wX: X in service, other waiting ; XY: X in service, other active Y ; aXY both active
mu={'L':m,'H':M}; la={'L':a,'H':b}; pr={'L':p,'H':q}
T={}
def t(x,y,r): T[(x,y)]=T.get((x,y),0)+r
for x in 'LH':
    for y in 'LH': t('w'+x,y+x,mu[x]*pr[y])      # x finishes -> active x ; waiting one enters with draw y
    for y in 'LH':
        t(x+y,'a'+''.join(sorted(x+y,key='LH'.index)),mu[x])  # x finishes, both active
        t(x+y,'w'+x,la[y])                                    # active y joins the queue
for (n,x,y) in (('aLL','L','L'),('aLH','L','H'),('aHH','H','H')):
    # x ends activity -> enters service with draw z, other y stays active ; and vice versa
    for z in 'LH':
        t(n,z+y,la[x]*pr[z]); t(n,z+x,la[y]*pr[z])
def solve(vals=None):
    P=sp.symbols('x0:9'); eq=[]
    for i,s in enumerate(st):
        e=sum(T.get((x,s),0)*P[j] for j,x in enumerate(st))-sum(T.get((s,x),0) for x in st)*P[i]
        eq.append(e.subs(vals) if vals else e)
    sol=sp.solve(eq[:8]+[sum(P)-1],P,dict=True)[0]
    return (sol[P[2]]+sol[P[3]]+sol[P[4]]+sol[P[5]])/2+sol[P[6]]+sol[P[7]]+sol[P[8]]
if __name__=="__main__":
    U=sp.factor(solve({m:1}))
    n,d=sp.fraction(sp.together(U)); r=sp.symbols('r',positive=True)
    N=sp.factor(sp.cancel(sp.together(n.subs(p,1/(1+r)))*(1+r)**2)); Dn=sp.factor(sp.cancel(sp.together(d.subs(p,1/(1+r)))*(1+r)**2))
    print(sp.degree(n,p),sp.degree(d,p))
    NP=sp.Poly(sp.expand(N),r);DP=sp.Poly(sp.expand(Dn),r)
    print("N",[sp.factor(c) for c in NP.all_coeffs()]); print("D",[sp.factor(c) for c in DP.all_coeffs()])
