# exact examples inside the interval f(k) <= e < f(k+1) (identical optimum is unique there), full 2^k chain
from loss1 import *
ex=[(4,F(1,100),9999000,F(99,400)),(4,F(1,50),None,F(199,800)),(5,F(1,20),178900,F(10,51)),(6,F(1,10),None,F(100,606))]
for k,rho,e,t in ex:
    lo,hi=f(k,rho),f(k+1,rho)
    if e is None: e=int(hi)
    e=F(e); assert lo<=e<hi
    d=[1-(k-1)*t]+[t]*(k-1); assert sum(d)==1
    Zid=[(e-j)*(1-erl(j,rho)) for j in range(1,k+12)]
    top=max(Zid); assert Zid.index(top)==k-1
    b=beta(d,rho); Z=(e-1/t)*(1-b)
    print("k",k,"rho",rho,"e",e,"range",float(lo),float(hi),"d1",d[0],"rest",t,"beta",b if k==4 else float(b),"Z-best identical =",Z-top if k==4 else "",float(Z-top),Z>top)
# Theorem C: random allocations: beta(d) >= beta_bar_ceil(1/dk), and Z(d) < best identical + 1
import random, math
random.seed(5); worst=-9
for _ in range(400):
    k=random.randint(2,4); w=sorted([random.randint(1,30) for _ in range(k)],reverse=True); s=sum(w)
    d=[F(x,s) for x in w]; rho=F(random.randint(1,60),random.randint(1,40)); K=math.ceil(1/d[-1])
    b=beta(d,rho); assert b>=erl(K,rho)
print("coupling inequality ok on 400 random cases")
