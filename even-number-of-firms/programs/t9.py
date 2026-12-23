# (a) error-bound lemma: |g*gain - Gamma(y)| <= 3n^2/g ; (b) random configurations always admit a profitable deviation; best-reply dynamics
from core import *
from t7 import Gamma
import random
random.seed(3)
worst=0
for n in (4,6,8,10):
    m=n//2
    for g in (F(n*n),F(5*n**3),F(6*n**4)):
        x=cand(n,g); L=solve(x,g)
        assert all(abs(L[i]-F(1,n))<=1/g for i in range(n))
        assert all(abs(x[i]-F(i+1,n))<=F(i+1)/g for i in range(m))
        for k in range(1,m+1):
            rest=x[:k-1]+x[k:]
            for t in range(0,6*n+1):
                y=F(t,6*n)
                gain=share_at(rest,y,g)-L[k-1]
                err=abs(g*gain-Gamma(n,k,y)); bound=F(3*n*n)/g
                assert err<=bound,(n,g,k,y)
                worst=max(worst,float(err/bound))
print('error bound ok; worst ratio err/bound =',worst)
cnt=0; mn=None
for _ in range(400):
    n=random.randint(3,6); g=F(random.choice([1,2,5,9,20,60,300]),random.choice([1,1,1,4]))
    x=sorted(F(random.randint(0,60),60) for _ in range(n))
    dv=deviations(x,g); gmax=max(dv)[0]
    assert gmax>0,(n,g,x)
    cnt+=1
print('random configurations: all',cnt,'admit a profitable deviation')
# best-reply dynamics
for n,g in [(3,F(5)),(4,F(3)),(4,F(12)),(5,F(40)),(6,F(40)),(6,F(20))]:
    x=sorted(F(random.randint(0,40),40) for _ in range(n)); hist=[]
    for step in range(60):
        dv=deviations(x,g); gain,k,y=max(dv)
        if gain==0: break
        k=random.choice([kk for gg,kk,yy in dv if gg>0]); y=[yy for gg,kk,yy in dv if kk==k][0]
        x=sorted(x[:k]+x[k+1:]+[y.limit_denominator(10**4)])
    print('BR dynamics n=%d g=%s:'%(n,g),'stopped at equilibrium after %d steps'%step if gain==0 else 'no equilibrium reached in 60 steps', [round(float(v),4) for v in x], ' candidate:',[round(float(v),4) for v in cand(n,g)] if n%2==0 else '')
