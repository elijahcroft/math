# Tests, in exact fractions, every step of the two proofs about the lost cow problem (proofs.md, sections C1 and C2).
import random
from fractions import Fraction as F
rng=random.Random(7)
def order_cost(b,g,o):            # half extra cost of finishing the rays in order o when ray i still holds mass g[i]
    c=F(0); rem=sum(g[i] for i in o)
    for i in o: rem-=g[i]; c+=b[i]*rem
    return c
n1=n2=n3=0
for _ in range(60000):
    # C1: one move on ray 0 from u to x, then any order (B, ray 0, A)
    k=rng.randint(2,5); w=[F(rng.randint(1,20)) for _ in range(k)]; p=[z/sum(w) for z in w]; b=[F(rng.randint(1,30)) for _ in range(k)]
    c=[b[i]*(1-p[i])/p[i] for i in range(k)]; H=lambda i,z: z/(z+c[i])
    u=[b[i]*F(rng.randint(0,12),12) for i in range(k)]
    if u[0]==b[0]: u[0]=F(0)
    g=[p[i]-H(i,u[i]) for i in range(k)]; x=u[0]+(b[0]-u[0])*F(rng.randint(1,12),12); g1=p[0]-H(0,x)
    Q=sum(g[1:]); assert Q<=1-p[0]==c[0]/(b[0]+c[0])
    o=list(range(1,k)); rng.shuffle(o); s=rng.randint(0,k-1) if x<b[0] else 0; B,A=o[:s],o[s:]
    after=x*(g1+Q)+order_cost(b,[g1]+g[1:],B+[0]+A); SB=sum(b[i] for i in B); QA=sum(g[i] for i in A)
    d1=after-order_cost(b,g,B+[0]+A); d2=after-order_cost(b,g,[0]+B+A)
    assert d1==x*(g1+Q)-(g[0]-g1)*SB and d2==x*g1-(b[0]-x)*Q+g1*SB+b[0]*QA
    assert max(d1,d2)>=0; n1+=1
    key=x*(u[0]+c[0])*(g[0]+Q)-(b[0]+c[0])*(x-u[0])*Q
    assert key>=0
    assert x*g1/(g[0]-g1)==x*(b[0]-x)*(u[0]+c[0])/((b[0]+c[0])*(x-u[0])); n2+=1
for _ in range(60000):
    # C2: identity for the pair of legs x (ray 1), y (ray 2) with free numbers for F1(x), F2(w), F2(y)
    r=lambda:F(rng.randint(0,40),rng.randint(1,40)); x,y,b1,p2,F1,F2w,F2y=(r() for _ in range(7))
    A=lambda z:b1*(p2-z)
    assert x*(1-F1-F2w)+y*(1-F1-F2y)+A(F2y)-A(F2w)==(x+y)*(1-F1)-(b1+y)*F2y+(b1-x)*F2w; n3+=1
print("all steps hold:",n1,n2,n3)
