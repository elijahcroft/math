# exact proof that the example has no symmetric equilibrium. alpha=1/2, mu=1, loads 3/10, 3/100, cost rates 2 and 1.
# b1=1, b2=x=y^2 ; the price coefficient P is fixed by the first-order condition of class 1.
import sympy as sp,sys
y,t=sp.symbols('y t',positive=True);R=sp.Rational
def model(r1,r2):
    x=y**2;b=[sp.Integer(1),x];r=[r1,r2]
    A=sp.zeros(2,2)
    for k in range(2):
        A[k,k]+=1
        for i in range(2):
            g=r[i]*b[i]/(b[i]+b[k]);A[k,k]-=g;A[k,i]-=g
    det=A[0,0]*A[1,1]-A[0,1]*A[1,0]
    w=[sp.cancel((A[1,1]-A[0,1])/det),sp.cancel((A[0,0]-A[1,0])/det)]
    V=(1+sum(r[i]*w[i]*b[i]/(b[i]+t) for i in range(2)))/(1-sum(r[i]*b[i]/(b[i]+t) for i in range(2)))
    dV=sp.diff(V,t)
    D=[sp.cancel(sp.together(-b[k]*dV.subs(t,b[k]))) for k in range(2)]
    assert all(sp.cancel(sp.together(V.subs(t,b[k])-w[k]))==0 for k in range(2)) # V(b_k)=W_k
    return V,D,w
def analyse(r1,r2,s,zs1,zs2):
    V,D,w=model(r1,r2)
    f=sp.numer(sp.together(y*D[0]-s*D[1])) # alpha P b1^a=c1 D1, alpha P b2^a=c2 D2 -> y = s D2/D1
    P=sp.Poly(sp.expand(f),y);print('candidate polynomial degree',P.degree(),'positive roots',P.count_roots(0,None)-(1 if P.eval(0)==0 else 0))
    ivs=[(a,b) for (a,b),m in P.intervals(eps=R(1,10**8)) if b>0]
    for a,b in ivs:
        print(' root y in [%.9f,%.9f], priority ratio b2/b1=%.8g'%(a,b,float(a)**2))
        for cls,zs in((2,zs2),(1,zs1)):
            for z in zs: # deviation to weight z^2 * own weight; z=0 is the limit of tiny weights
                bk=y**2 if cls==2 else sp.Integer(1)
                h=sp.together(V.subs(t,z**2*bk)-w[cls-1]+2*D[cls-1]*(z-1)) # change of (delay + price/c)
                N=sp.Poly(sp.expand(sp.numer(h)),y);Q=sp.Poly(sp.expand(sp.denom(h)),y)
                v=h.subs(y,a)
                if v<0 and N.count_roots(a,b)==0 and Q.count_roots(a,b)==0:
                    print('   class',cls,'gains by moving to',z**2,'times its weight: change of cost per unit waiting cost in [%.6f..%.6f], certified <0'%(float(v),float(h.subs(y,b))));break
            else: continue
            break
        else: print('   NOT EXCLUDED')
if __name__=="__main__":
    zs=[R(0),R(1,10),R(1,3),R(1,2),R(2),R(3),R(5),R(10),R(30),R(100)]
    analyse(R(3,10),R(3,100),R(1,2),zs,zs)
