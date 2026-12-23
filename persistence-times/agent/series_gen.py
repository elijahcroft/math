# Near-threshold expansion of the action for arbitrary infectivities lambda (moments M_k = sum f_i lambda_i^k, M_1=1)
# and arbitrary infectious-period law (moments s_k = E T^{k+1}/(k+1)!, s_0=1).
# slow variables F (force of infection) and z (multiplier).  dA/dbeta = beta^{-2} int F z dt.
import sympy as sp, sys, time
from sympy import Poly, Rational as R
N=int(sys.argv[1])       # orders: F'=..., up to total degree N in (F,z,e)
F,z,e,l=sp.symbols('F z e l'); s=(sp.Integer(1),)+sp.symbols('s1:8'); M=(sp.Integer(1),sp.Integer(1))+sp.symbols('M2:12')
s1=s[1]
gens=(F,z,e,l)
def tr(p,n):
    p=Poly(sp.expand(p),*gens)
    return sp.Add(*[c*F**a*z**b*e**k*l**q for (a,b,k,q),c in p.terms() if a+b+k<=n])
def mom(p):   # sum over groups f_i p(lambda_i)
    p=Poly(sp.expand(p),l); return sp.expand(sp.Add(*[c*M[q] for (q,),c in p.terms()]))
b=1+e
P=0;Q=0      # F'=P, z'=Q
def D(p): return sp.diff(p,F)*P+sp.diff(p,z)*Q
def expsec(g,n):
    # returns list E_k : coefficient functions with exp(int_t^{t+T} g) = sum_k E_k T^k  (E_0=1)
    ders=[g]
    for k in range(1,n): ders.append(tr(D(ders[-1]),n))
    a=[0]+[ders[k]/sp.factorial(k+1) for k in range(n)]   # int = sum a_k T^k
    E=[sp.Integer(1)]
    for k in range(1,n+1):
        E.append(tr(sum(R(j,k)*a[j]*E[k-j] for j in range(1,k+1)),n))
    return E
phi=sp.Integer(1); Y=sp.Integer(0)
for n in range(1,N+1):
    t0=time.time()
    # phi to degree n : phi = E exp(int g), g = F(1-phi)-l z ;  F(1-phi) needs phi to degree n-1
    # but derivatives D need P,Q to degree n (D raises degree by one, acting on degree>=1), so solve jointly:
    # unknown degree-n parts of P,Q enter phi_{n}: via s1*D g with g=-l z -> -l s1 Q_n ; Y_n: -s1 h' -> -s1 P_n
    g=tr(F*(1-phi)-l*z,n)
    E=expsec(g,n)
    phin=tr(sum(E[k]*s[k-1]*sp.factorial(k) for k in range(1,n+1)) + 1,n)
    # Y(t)=int_0^inf du h(t-u) E[1_{T>u} exp(int_{t-u}^{t-u+T} g)]
    # = sum_j (-D)^j/j! [ h * sum_k E_k * E[T^{k+j+1}]/(j+1) ]
    h=tr(F*(1-Y),n)
    Yn=0
    for j in range(0,n):
        q=tr(h*sum(E[k]*s[k+j]*sp.factorial(k+j+1) for k in range(0,n-j) if k+j<len(s)),n)
        for _ in range(j): q=tr(-D(q),n)
        Yn+=q/sp.factorial(j+1)
    Yn=tr(Yn,n)
    # constraints with P,Q correct to degree n-1; residuals give P_n,Q_n
    rF=tr(mom(b*l*Yn)-F,n); rz=tr(mom(b*(1-Yn)*(1-phin))-z,n)
    dP=sp.expand(rF/s1); dQ=sp.expand(-rz/s1)
    # rF = known - s1 dP = 0 ; rz: 1-phi contains -(-l s1 Q)=+l s1 Q -> rz + s1 dQ = 0
    P=sp.expand(P+dP); Q=sp.expand(Q+dQ)
    phi=tr(phin - l*s1*dQ,n); Y=tr(Yn - s1*dP,n)
    print('deg',n,'time',round(time.time()-t0,1),flush=True)
print("F' =",sp.factor(tr(P,2))); print("z' =",sp.factor(tr(Q,2)))
# heteroclinic z=Z(F): Z'(F) P = Q
Z=0
def tr2(p,n):
    p=Poly(sp.expand(p),F,e); return sp.Add(*[c*F**a*e**k for (a,k),c in p.terms() if a+k<=n])
A1=s1*M[2]
Z=(e-F)/A1
for n in range(2,N):
    # unknown Zn homogeneous degree n in (F,e)
    cs=sp.symbols('c0:%d'%(n+1)); Zt=Z+sum(cs[i]*F**i*e**(n-i) for i in range(n+1))
    res=sp.expand(sp.diff(Zt,F)*P.subs(z,Zt)-Q.subs(z,Zt))
    p=Poly(res,F,e); eqs=[c for (a,k),c in p.terms() if a+k==n+1]
    sol=sp.solve(eqs,cs,dict=True); assert len(sol)==1 and len(sol[0])==n+1,(sol)
    Z=sp.expand(Zt.subs(sol[0]))
# endemic point: Fstar where Z=0 : series
Fs=e
for n in range(2,N):
    c=sp.Symbol('c'); r=sp.expand(Z.subs(F,Fs+c*e**n)); r=r.coeff(e,n); Fs=Fs+sp.solve(r,c)[0]*e**n
print('F*=',sp.simplify(Fs))
# int F z dt = int F Z dF / P(F,Z)  from F* to 0.   P(F,Z)= -F*Z*(...)  -> ratio analytic
PZ=sp.expand(P.subs(z,Z)); 
# PZ = F * Z * r(F,e):  find r by series division on degree
r=0
target=tr2(sp.expand(PZ/F),N-1)
for n in range(0,N-1):
    res=tr2(sp.expand(target-Z*r),n+1); 
    cs=sp.symbols('k0:%d'%(n+1)); t=sum(cs[i]*F**i*e**(n-i) for i in range(n+1))
    eq=Poly(sp.expand(res-(e-F)/A1*t),F,e); eqs=[c for (a,k),c in eq.terms() if a+k==n+1]
    sol=sp.solve(eqs,cs,dict=True); assert len(sol)==1; r=sp.expand(r+t.subs(sol[0]))
# 1/r
inv=1/r.subs({F:0,e:0}); iv=inv
for n in range(1,N-1): iv=tr2(iv*(2-r*iv),n)
I=sp.integrate(sp.expand(-iv),(F,0,F)); I=sp.expand(I.subs(F,Fs)); I=sum(sp.simplify(I.coeff(e,k))*e**k for k in range(0,N))
dA=sp.series(I/(1+e)**2,e,0,N).removeO()
A=sp.integrate(sp.expand(dA),(e,0,e))
import pickle; 
for k in range(2,N+1):
    ck=sp.factor(sp.expand(A).coeff(e,k)); print('A coeff e^%d ='%k,ck)
    expo=sp.factor(ck.subs({s[i]:1 for i in range(1,8)})); print('   exponential:',expo)
    print('   difference  :',sp.factor(ck-expo))
    print('   homogeneous :',sp.factor(ck.subs({M[i]:1 for i in range(2,12)})))
