# second program, shares nothing with exact1.py: Gaussian rationals, solves the 2x2 / Vandermonde interpolation system from the nodes
from fractions import Fraction as F
class G:
    __slots__=('a','b')
    def __init__(s,a,b=0): s.a=F(a); s.b=F(b)
    def __add__(s,o): return G(s.a+o.a,s.b+o.b)
    def __sub__(s,o): return G(s.a-o.a,s.b-o.b)
    def __mul__(s,o): return G(s.a*o.a-s.b*o.b,s.a*o.b+s.b*o.a)
    def inv(s): d=s.a**2+s.b**2; return G(s.a/d,-s.b/d)
def pw(z,e):
    r=G(1)
    for _ in range(e): r=r*z
    return r
def ev(p,z):
    r=G(0)
    for c in reversed(p): r=r*z+c
    return r
def der(p): return [G(i)*c for i,c in enumerate(p)][1:]
def interp(nodes,p):               # solve Vandermonde by Gauss elimination
    n=len(nodes); M=[[pw(z,j) for j in range(n)]+[ev(p,z)] for z in nodes]
    for i in range(n):
        q=next(r for r in range(i,n) if M[r][i].a or M[r][i].b); M[i],M[q]=M[q],M[i]; iv=M[i][i].inv(); M[i]=[x*iv for x in M[i]]
        for r in range(n):
            if r!=i: t=M[r][i]; M[r]=[x-t*y for x,y in zip(M[r],M[i])]
    return [M[i][n] for i in range(n)]
def err(nodes,p,k,x):
    q=interp(nodes,p); d=list(p)
    for _ in range(k): d=der(d); q=der(q)
    return ev(d,x)-ev(q,x)
def claimed(nodes,k,x):
    f=[G(1)]
    for z in nodes:
        nf=[G(0)]+f
        for i,c in enumerate(f): nf[i]=nf[i]-z*c
        f=nf
    for _ in range(k): f=der(f)
    v=ev(f,x); m=1
    for i in range(2,len(nodes)+1): m*=i
    return G(v.a/m,v.b/m)
def con(z): return G(z.a,-z.b)
z3=[G(0),G(0),G(0),G(F(1,6))]
for nm,z,x in (('z=1 (79+60i)/100',G(F(79,100),F(3,5)),1),('z=1 (4+3i)/5',G(F(4,5),F(3,5)),1),('z=0 (1+9i)/10',G(F(1,10),F(9,10)),0),('z=0 i',G(0,1),0)):
    N=[z,con(z)]; e=err(N,z3,1,G(x)); c=claimed(N,1,G(x)); print(nm,'error',e.a,e.b,'claimed +-',c.a,c.b,'VIOLATION',abs(e.a)>abs(c.a))
# n=4, k=1 and k=3, four distinct nodes
N=[G(F(399,401),F(40,401)),G(F(99,101),F(20,101))]; N+= [con(z) for z in N]
for k in (1,2,3):
    t=20; p=[G(0)]*t+[G(F(1,t*(t-1)*(t-2)*(t-3)))]; e=err(N,p,k,G(1)); c=claimed(N,k,G(1)); print('n=4 k',k,'t=20 ratio',float(abs(e.a)/abs(c.a)),'imag',e.b,c.b)
# non-monomial example: nodes z^2-z+1=0 (exp(+-i pi/3)); use exact algebra in Q[w]/(w^2-w+1)
class E:                            # a+b w, w^2=w-1
    def __init__(s,a,b=0): s.a=F(a); s.b=F(b)
    def __add__(s,o): return E(s.a+o.a,s.b+o.b)
    def __mul__(s,o): return E(s.a*o.a-s.b*o.b, s.a*o.b+s.b*o.a+s.b*o.b)
g=[F(0),F(0),F(12,577),F(575,6*577),F(-2,577)]      # g''=(24+575 z-24 z^2)/577
def evE(p,z):
    r=E(0)
    for c in reversed(p): r=r*z+E(c)
    return r
w=E(0,1); wb=E(1,-1); d=evE(g,w); db=evE(g,wb)       # ghat' = (g(w)-g(wb))/(w-wb), w-wb = -1+2w
# g(w)=a+bw, g(wb)=a+b-bw -> difference = b(2w-1) -> ghat'=b
assert db.a==d.a+d.b and db.b==-d.b
gp=sum(i*c for i,c in enumerate(g)); val=gp-d.b
print("g''(z)*577:",[str(577*i*(i-1)*c) for i,c in enumerate(g)][2:],"L(g)=g'(1)-ghat'(1)=",val,float(val),"claimed 1/2; VIOLATION",val>F(1,2),' 575^2+48^2==577^2:',575**2+48**2==577**2)
# all monomials at these nodes, z=1 : c_t=(t-h_{t-1})/(t(t-1)) with h_i in {1,1,0,-1,-1,0}
h=[1,1,0,-1,-1,0]; cs=[F(t-h[(t-1)%6],t*(t-1)) for t in range(2,400)]; print('monomials t=2..: ',[str(c) for c in cs[:8]],'max',max(cs),'attained at t=',[i+2 for i,c in enumerate(cs) if c==max(cs)])
def pwE(z,m):
    r=E(1)
    for _ in range(m): r=r*z
    return r
assert all((F(t)-pwE(w,t).b)/(t*(t-1))==cs[t-2] for t in range(2,100))
