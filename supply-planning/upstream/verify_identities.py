# Tests (exact integers / Fractions) of every formula used in result.md.
# (1) second-difference identities for T1 f(x)=x1 f(x-e1+e2)+(M-x1) f(x), T2 f(x)=x2 f(x-e2)+(M-x2) f(x) on random integer f
# (2) admission operator A: preserves SM; preserves C1; preserves UC given C1; lower bounds used in Theorem B
# (3) the 2x2 example where A destroys convexity in x2
import random
from fractions import Fraction as F
random.seed(1)
M=7
S=[(a,b) for a in range(M+1) for b in range(M+1-a)]
def D(f,x,p,q):
    g=lambda d: f[(x[0]+d[0],x[1]+d[1])]
    return g((p[0]+q[0],p[1]+q[1]))-g(p)-g(q)+g((0,0))
e1=(1,0); e2=(0,1)
def T1(f): return {x:(x[0]*f[(x[0]-1,x[1]+1)] if x[0]>0 else 0)+(M-x[0])*f[x] for x in S}
def T2(f): return {x:(x[1]*f[(x[0],x[1]-1)] if x[1]>0 else 0)+(M-x[1])*f[x] for x in S}
def A(f,ce): return {x:(min(ce+f[x],f[(x[0]+1,x[1])]) if sum(x)<M else ce+f[x]) for x in S}
def a_(f,x): return D(f,x,e1,e1)
def b_(f,x): return D(f,x,e1,e2)
def c_(f,x): return D(f,x,e2,e2)
def get(h,f,x):   # value of a second difference at x, 0-weighted if x outside
    return h(f,x)
cnt=0
for trial in range(300):
    f={x:random.randint(-50,50) for x in S}
    g1=T1(f); g2=T2(f)
    for x in S:
        if sum(x)+2>M: continue
        x1,x2=x
        xd=(x1-1,x2+1); xm=(x1,x2-1)
        nb=lambda h,y,w: (w*h(f,y) if w!=0 else 0)
        assert a_(g1,x)==nb(a_,xd,x1)+(M-x1-2)*a_(f,x)+2*b_(f,x)
        assert b_(g1,x)==nb(b_,xd,x1)+(M-x1-1)*b_(f,x)+c_(f,x)
        assert c_(g1,x)==nb(c_,xd,x1)+(M-x1)*c_(f,x)
        assert a_(g2,x)==nb(a_,xm,x2)+(M-x2)*a_(f,x)
        assert b_(g2,x)==nb(b_,xm,x2)+(M-x2-1)*b_(f,x)
        assert c_(g2,x)==nb(c_,xm,x2)+(M-x2-2)*c_(f,x)
        cnt+=6
print('T1/T2 identities checked',cnt,'times: OK')
# (2) random functions with C1, SM, UC : f = g(n)+h(x1)+k*(x1*x2+x1*(x1-1)/2)+lin, plus images under T1,T2,A of such
def rnd_convex(L):
    inc=sorted(random.randint(0,6) for _ in range(L)); v=[0]
    for t in inc: v.append(v[-1]+t)
    return v
def base():
    g=rnd_convex(M+2); h=rnd_convex(M+2); k=random.randint(0,3); l1=random.randint(0,3); l2=random.randint(0,3)
    return {x:F(g[x[0]+x[1]]+h[x[0]]+k*(x[0]*x[1]+x[0]*(x[0]-1)//2)+(l1+l2)*x[0]+l2*x[1]) for x in S}
def props(f):
    C1=all(a_(f,x)>=0 for x in S if sum(x)+2<=M); SM=all(b_(f,x)>=0 for x in S if sum(x)+2<=M)
    UC=all(a_(f,x)>=b_(f,x) for x in S if sum(x)+2<=M); C2=all(c_(f,x)>=0 for x in S if sum(x)+2<=M)
    return C1,SM,UC,C2
nA=0; lostC2=0
for trial in range(4000):
    f=base()
    for step in range(random.randint(0,3)):
        r=random.random()
        if r<0.4: f=A(f,F(random.randint(0,40),random.randint(1,4)))
        elif r<0.7:
            f=T1(f)
        else: f=T2(f)
    C1,SM,UC,C2=props(f)
    ce=F(random.randint(0,60),random.randint(1,5))
    Af=A(f,ce); C1a,SMa,UCa,C2a=props(Af)
    if SM: assert SMa
    if C1: assert C1a
    if C1 and UC: assert UCa
    if C2 and not C2a: lostC2+=1
    nA+=1
print('A preserves SM / C1 / (UC given C1): no failure in',nA,'random functions;  A destroyed convexity in x2 in',lostC2,'of them')
# (3) explicit example: f = x1^2 + x1*x2, ce = 2
f={x:F(x[0]*x[0]+x[0]*x[1]) for x in S}
print('f=x1^2+x1x2: (D11,D12,D22) =',a_(f,(0,0)),b_(f,(0,0)),c_(f,(0,0)),' props C1,SM,UC,C2:',props(f))
Af=A(f,F(2)); print('A f at (0,0),(0,1),(0,2):',Af[(0,0)],Af[(0,1)],Af[(0,2)],' D22(Af)(0,0) =',c_(Af,(0,0)))
