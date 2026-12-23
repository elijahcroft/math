# R_ind = beta A/(1+beta p A), A = E int K dt. Exact rational check: truncated jump chain gives rigorous lower/upper bounds for A.
from fractions import Fraction as F
import random
def bounds(b,g,d,K=26):
    tot=b+g+d; dist={1:F(1)}; EN=F(0)
    for k in range(K):
        m=sum(dist.values()); EN+=m; nd={}
        for s,q in dist.items():
            nd[s+1]=nd.get(s+1,F(0))+q*b/tot
            if s>1: nd[s-1]=nd.get(s-1,F(0))+q*g/tot
        dist=nd
    rest=sum(dist.values())*tot/d          # remaining jumps are at most geometric with success d/tot
    return EN/tot,(EN+rest)/tot
R=lambda beta,p,A: beta*A/(1+beta*p*A)
random.seed(4); ok=[0,0,0]; und=[0,0,0]; bad=[0,0,0]
for _ in range(120):
    beta=F(random.randint(1,12),4); g=F(random.randint(1,8),4); d=F(random.randint(4,16),4); p=F(random.randint(1,8),10); e=F(1,10)
    lo,hi=(R(beta,p,a) for a in bounds(beta*p,g,d))
    for i,(p2,g2,d2) in enumerate(((p+e,g,d),(p,g,d+F(1,4)),(p,g-F(1,4),d+F(1,4)))):
        if g2<0: continue
        l2,h2=(R(beta,p2,a) for a in bounds(beta*p2,g2,d2))
        if h2<lo: ok[i]+=1
        elif l2>hi: bad[i]+=1
        else: und[i]+=1
print("certified decreases [in p, in delta, in delta with gamma+delta fixed]",ok,"certified increases",bad,"undecided by the bounds",und)
