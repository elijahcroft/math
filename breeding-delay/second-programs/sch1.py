# Schreiber 2025: A(tau)=[[1-d,d],[d,1-d]] diag(g1,g2), g_i=exp(-m_i tau)(1+b_i tau), b_i=theta a_i alpha_i/beta_i
# claim: if (b1+b2)/2>(m1+m2)/2 the dominant eigenvalue crosses 1 exactly once.  exact check with rational bounds of exp
from fractions import Fraction as F
import math
def expneg(x,N=60):          # bounds for exp(-x), x>=0 rational: 1/exp(x) with Taylor + remainder
    k=max(1,int(x)+1); y=x/k; s=F(0); t=F(1)
    for n in range(N): s+=t; t=t*y/(n+1)
    lo=s; hi=s+2*t           # remainder < 2*next term for y<=1
    lo=F(math.floor(lo*10**40),10**40); hi=F(math.ceil(hi*10**40),10**40)
    return 1/hi**k,1/lo**k
def sign(b,m,d,tau):         # sign of lambda-1: lambda<1 iff trace/2<... : p(1)=1-tr+det>0 and det<1 and tr<2
    r=[]
    for i in(0,1):
        lo,hi=expneg(m[i]*tau); q=1+b[i]*tau; r.append((lo*q,hi*q))
    def p1(g,h): return 1-(1-d)*(g+h)+(1-2*d)*g*h
    vals=[p1(g,h) for g in r[0] for h in r[1]]   # bilinear: extremes at corners
    tr=[(1-d)*(g+h) for g in r[0] for h in r[1]]
    if max(vals)<0: return +1          # real char. polynomial negative at 1 => largest root >1
    if min(vals)>0 and max(tr)<2: return -1   # both roots (real, positive matrix) on the same side of 1 with sum<2
    if min(vals)>0 and min(tr)>2: return +1
    return 0
if __name__=='__main__':
    for d,b,m,ts in [(F(1,2),(F(6),F(1,2)),(F(2),F(1,20)),['1/20','1/10','1','2','3','4','5','10','20','60','80','100']),
                     (F(1,4),(F(6),F(1,2)),(F(2),F(1,20)),['1/20','1/10','1/2','1','3/2','2','3','10','60','80','100']),
                     (F(1,10),(F(12),F(1,10)),(F(4),F(1,100)),['1/50','1/10','1/4','1/2','3/4','1','3/2','2','3','100','400','500','700'])]:
        assert sum(b)>sum(m)
        print('d',d,'b',b,'m',m,[(t,sign(b,m,d,F(t))) for t in ts])
