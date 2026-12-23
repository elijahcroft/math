# Sakaguchi keep-or-exchange, n players, thresholds a_i, F_j(x)=a_j x+(x-a_j)^+ ; exact piecewise polynomials via Fractions
from fractions import Fraction as F
import random
def pmul(p,q):
    r=[F(0)]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q): r[i+j]+=x*y
    return r
ev=lambda p,x: sum(c*x**k for k,c in enumerate(p))
integ=lambda p,a,b: sum(c*(b**(k+1)-a**(k+1))/(k+1) for k,c in enumerate(p))
def G(a,i,x):
    r=F(1)
    for j,b in enumerate(a):
        if j!=i: r*=b*x+max(x-b,0)
    return r
def IG(a,i):
    cut=sorted(set([F(0),F(1)]+[b for j,b in enumerate(a) if j!=i])); s=F(0)
    for lo,hi in zip(cut,cut[1:]):
        p=[F(1)]
        for j,b in enumerate(a):
            if j!=i: p=pmul(p,[F(0),b] if hi<=b else [-b,1+b])
        s+=integ(p,lo,hi)
    return s
# (1) root of n a^(2n-2)+(n-1)a^(2n-1)=1 and check of the equilibrium condition
for n in (2,3,4,5,10):
    lo,hi=F(0),F(1)
    for _ in range(60):
        m=(lo+hi)/2
        if n*m**(2*n-2)+(n-1)*m**(2*n-1)<1: lo=m
        else: hi=m
    a=F(round(lo*10**12),10**12); print(n,float(a),"G(a)-int G =",float(G([a]*n,0,a)-IG([a]*n,0)))
# (2) the inequality used in the proof: for a1<a2 with player 2 indifferent, player 1 is NOT: test the chain
rnd=random.Random(3); c=0
for _ in range(4000):
    n=rnd.randint(2,5); a=[F(rnd.randint(1,59),60) for _ in range(n)]
    if a[0]==a[1]: continue
    if a[0]>a[1]: a[0],a[1]=a[1],a[0]
    a1,a2=a[0],a[1]; d=a2-a1
    P=lambda x:G(a[2:]+[F(0)],n-2,x)
    e1=G(a,0,a1)-IG(a,0); e2=G(a,1,a2)-IG(a,1)
    # claim: if e2>=0 then e2-e1 >= d*P(a2)*(a2-d*(1-a2)) >0, so e1=e2=0 impossible
    if e2>=0: c+=1; assert e2-e1>=d*P(a2)*(a2-d*(1-a2))>0
print("asymmetric cases checked",c)
# (3) best-response iteration from random starts, n=4
def br(a,i):
    c=IG(a,i); lo,hi=F(0),F(1)
    for _ in range(30):
        m=(lo+hi)/2
        if G(a,i,m)<c: lo=m
        else: hi=m
    return F(round(lo*10**8),10**8)
for s in range(3):
    a=[F(rnd.randint(1,99),100) for _ in range(4)]
    for _ in range(25):
        for i in range(4): a[i]=br(a,i)
    print([float(x) for x in a])
