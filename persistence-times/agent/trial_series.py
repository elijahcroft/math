# Explicit trial path (gamma=1, beta=1+e). x runs from e to 0, x' = -(2m/(m+1)) x (e-x)
#  y_iv = (1/m)[ (x+2x(e-x)(1-l/M2))/(1+e) + (2v/(m+1)-1) x(e-x) ],  v=1..m   (fractions of group i)
#  infection flux a_i0 = x(1-Y_i)(1-l*zeta), zeta = 2m(e-x)/((m+1)M2);   a_iv = a_i0 - sum_{w<=v} y_iw'
# cost S = int sum_i f_i sum_v W_iv ell(a_iv/W_iv) dt.  Expand S in e, symbolic m, lambda-moments.
# everything is written with x=e*u and truncated power series in e; dt = (m+1)/(2 m e) du/(u(1-u))
import sympy as sp
e,u,l,M2,M3,m,v,w=sp.symbols('e u l M2 M3 m v w',positive=True)
K=5
def S_(ex):  # to coefficient list in e (polynomial in e)
    p=sp.Poly(sp.expand(ex),e); r=[0]*K
    for (k,),c in p.terms():
        if k<K: r[k]=sp.expand(c)
    return r
def mul(a,b): return [sp.expand(sum(a[i]*b[k-i] for i in range(k+1))) for k in range(K)]
def add(a,b,s=1): return [sp.expand(p+s*q) for p,q in zip(a,b)]
def scal(a,c): return [sp.expand(c*p) for p in a]
inv1e=[(-1)**k*sp.Integer(1) for k in range(K)]       # 1/(1+e)
x=S_(e*u); t=S_(e*(1-u)); one=S_(1)
xt=mul(x,t)
Y=mul(add(x,scal(xt,2*(1-l/M2))),inv1e)
def yv(v): return scal(add(Y,scal(xt,2*v/(m+1)-1)),1/m)
# derivative along the path: d/dt = (dx/dt) d/dx ; at fixed e, x=e u -> d/dx=(1/e)d/du ; xdot=-(2m/(m+1)) e^2 u(1-u)
def ddt(a):
    r=[0]*K
    for k in range(K-1): r[k+1]=sp.expand(-(2*m/(m+1))*u*(1-u)*sp.diff(a[k],u))
    return r
W0=mul(x,add(one,Y,-1))
r0=scal(t,-l*2*m/((m+1)*M2))              # rho_0-1 exactly
a0=mul(W0,add(one,r0))
cum=[sp.expand(sp.simplify(sp.summation(c,(w,1,v)))) for c in ddt(yv(w))]
av=add(a0,cum,-1); Wv=scal(yv(v),m)
# rho_v-1=(av-Wv)/Wv ; both have factor e u ; divide
num=add(av,Wv,-1); 
num=[sp.expand(sp.cancel(c/u)) for c in num[1:]]+[0]; den=[sp.expand(sp.cancel(c/u)) for c in Wv[1:]]+[0]
assert den[0]==1
inv=[sp.Integer(1)]
for k in range(1,K-1): inv.append(sp.expand(-sum(den[j]*inv[k-j] for j in range(1,k+1))))
inv.append(0)
rv=mul(num,inv)[:4]+[0]       # valid through e^3
print('rho_v-1: e^0:',rv[0],' e^1:',sp.factor(rv[1]),' e^2:',sp.factor(rv[2]))
def ell(r): r2=mul(r,r); return add(scal(r2,sp.Rational(1,2)),scal(mul(r2,r),-sp.Rational(1,6)))   # + O(r^4)
L0=mul(W0,ell(r0)); Lv=mul(Wv,ell(rv))
L=[sp.expand(p+sp.summation(q,(v,1,m))) for p,q in zip(L0,Lv)]
def moms(ex):
    p=sp.Poly(sp.expand(ex),l); return sum(c*{0:1,1:1,2:M2,3:M3}[k[0]] for k,c in p.terms())
out=[]
for k in (3,4):
    q=sp.cancel(sp.together(moms(L[k])*(m+1)/(2*m*u*(1-u)))); assert sp.denom(q).free_symbols.isdisjoint({u}),q
    print("integrand order",k-1,sp.factor(q)); out.append(sp.factor(sp.integrate(sp.expand(q),(u,0,1))))
print('S = e^2*',out[0],' + e^3*',out[1])
d1,d2,d3=sp.symbols('d1 d2 d3'); D=d1*e+d2*e**2+d3*e**3
M4=sp.Symbol('M4')
eq=sp.expand((1+e)*(1-M2*D+M3*D**2-M4*D**3)-1)
s=sp.solve([eq.coeff(e,1),eq.coeff(e,2)],[d1,d2],dict=True)[0]
A=sp.expand((D-M2*D**2/2+M3*D**3/3-D*(1-e+e**2)).subs(s))
a2=sp.factor(A.coeff(e,2)); a3=sp.factor(sp.simplify(A.coeff(e,3)))
print('A = e^2*',a2,' + e^3*',a3)
print('S-A: e^2:',sp.simplify(out[0]-a2),'  e^3:',sp.factor(sp.simplify(out[1]-a3)))
