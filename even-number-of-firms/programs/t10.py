from core import *
import random
random.seed(2)
# (a) right part of own segment: no gain for ANY g (certificate lemma), k<m
for n in (4,6,8,10):
    m=n//2
    for g in (F(1,20),F(1,2),F(2),F(7),F(30),F(500)):
        x=cand(n,g); L=solve(x,g)
        for k in range(1,m):
            rest=x[:k-1]+x[k:]
            for t in range(0,41):
                y=x[k-1]+(x[k]-x[k-1])*F(t,40)
                assert share_at(rest,y,g)<=L[k-1]
print('own segment, right part: ok for all tested g')
# (b) certificate lemma on random instances: trial b~ with b~_0<=0, b~_n>=1, g(L~_{i+1}-L~_i) >= phi_i(b~_i) (i<j), <= (i>=j)  =>  L_j <= L~_j
ok=0
for _ in range(200000):
    n=random.randint(2,6); g=F(random.randint(1,40),random.randint(1,6))
    x=sorted(F(random.randint(0,12),12) for _ in range(n))
    bt=[F(random.randint(-3,0),12)]
    for i in range(n): bt.append(bt[-1]+F(random.randint(1,8),24))
    if bt[-1]<1: continue
    Lt=[bt[i+1]-bt[i] for i in range(n)]
    phi=[abs(bt[i+1]-x[i])-abs(bt[i+1]-x[i+1]) for i in range(n-1)]
    r=[g*(Lt[i+1]-Lt[i])-phi[i] for i in range(n-1)]
    for j in range(n):       # 0-based firm j ; indices i<j need r>=0, i>=j need r<=0
        if all(r[i]>=0 for i in range(j)) and all(r[i]<=0 for i in range(j,n-1)):
            L=solve(x,g); assert L[j]<=Lt[j],(x,g,bt,j); ok+=1
print('certificate lemma ok on',ok,'instances')
# (c) n=6 polynomial
import math
f=lambda g: g**4-27*g**3-84*g**2-68*g-16
lo,hi=20.0,40.0
for _ in range(80):
    mid=(lo+hi)/2
    if f(mid)>0: hi=mid
    else: lo=mid
print('n=6 root of g^4-27g^3-84g^2-68g-16:',hi,' ; 4+2sqrt5=',4+2*math.sqrt(5))
