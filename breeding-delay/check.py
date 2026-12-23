# Own exact check: dominant eigenvalue of [[(1-d)g1, d g2],[d g1,(1-d)g2]], g_i = exp(-m_i t)(1+b_i t), compared with 1.
from fractions import Fraction as F
import random, math
def expb(x,N=40):                       # lower and upper bound of exp(-x), x>=0, by halving and an alternating-free Taylor sum of exp(x)
    k=0
    while x>1: x/=2; k+=1
    s=t=F(1)
    for i in range(1,N): t=t*x/i; s+=t
    lo,hi=s,s+2*t*x/N                    # exp(x) in [lo,hi]
    def cut(a,b,D=10**40): return F(a.numerator*D//a.denominator,D),F(-(-b.numerator*D//b.denominator),D)
    lo,hi=cut(lo,hi)
    for _ in range(k): lo,hi=cut(lo*lo,hi*hi)
    return 1/hi,1/lo
def side(d,b,m,t):                       # +1 above 1, -1 below 1 ; nonnegative matrix: radius<1 iff 1-a11>0 and det(I-A)>0 (and 1-a22>0 follows)
    g=[[e*(1+bi*t) for e in expb(mi*t)] for bi,mi in zip(b,m)]; out=set()
    for i in (0,1):                      # radius is increasing in g1 and g2, so the two corners are enough
        g1,g2=g[0][i],g[1][i]; ok=1-(1-d)*g1>0 and 1-(1-d)*g2>0 and 1-(1-d)*(g1+g2)+(1-2*d)*g1*g2>0; out.add(-1 if ok else 1)
    assert len(out)==1; return out.pop()
d,b,m=F(1,10),(F(12),F(1,10)),(F(4),F(1,100))
print('mean gain',sum(b)/2,'> mean mortality',sum(m)/2)
print([(str(t),'lives' if side(d,b,m,t)>0 else 'dies') for t in map(F,('1/50','1/10','1/4','1/2','3/4','1','3/2','2','3','100','400','500','700'))])
rnd=random.Random(3)                     # equal mortalities: number of sign changes on a fine grid (floating point)
def r(d,b,m,t):
    g1,g2=[math.exp(-mi*t)*(1+bi*t) for bi,mi in zip(b,m)]; s=(1-d)*(g1+g2); return (s+math.sqrt(max(0,s*s-4*(1-2*d)*g1*g2)))/2-1
cnt={}
for _ in range(1500):
    d=rnd.uniform(.01,.99); b=(10**rnd.uniform(-2,2),10**rnd.uniform(-2,2)); mm=sum(b)/2*rnd.uniform(.02,.98); sg=[r(d,b,(mm,mm),10**(-6+0.02*i)/mm)>0 for i in range(500)]
    c=sum(x!=y for x,y in zip(sg,sg[1:])); cnt[c]=cnt.get(c,0)+1
print('equal mortalities, number of crossings in 1500 random sets:',cnt)
