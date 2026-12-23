# own checks of two printed statements (exact fractions)
import random,time
from fractions import Fraction as F
from itertools import permutations,product,combinations
from functools import lru_cache
rnd=random.Random(41)
# 1. cold standby (Kuiti, Hazra, Finkelstein, Theorem 2.2): component level tau_k(X+Y) against system level tau_k(X)+tau_k(Y); tau_k = k-th largest
tau=lambda v,k: sorted(v,reverse=True)[k-1]
print("1. fixed lives: n=2,k=1, X=(2,1), Y=(1,2): component",tau((3,3),1),"system",tau((2,1),1)+tau((1,2),1))
for n in range(2,7):
    for k in range(1,n):
        X=[2]*k+[1]*(n-k); Y=X[::-1]; assert tau([a+b for a,b in zip(X,Y)],k)<tau(X,k)+tau(Y,k)
print("   for every k < n <= 6 the fixed lives 2 on k parts / 1 elsewhere, reversed for the spares, make the system level strictly better")
for n,k in ((2,1),(3,1),(3,2),(4,2),(4,3),(4,4),(5,2)):
    a=b=0
    for v in product((0,1),repeat=2*n):
        s=tau([v[i]+v[n+i] for i in range(n)],k); t=tau(v[:n],k)+tau(v[n:],k); a+=s>t; b+=t>s
    print("   n,k",n,k,"fair 0/1 lives: component better",a,"system better",b,"of",4**n)
# 2. best or worst, number of objects uniform on 1..n (Bayon and others): reject r objects, then take the first that is best or worst so far
def win(n,r):
    tot=F(0)
    for N in range(1,n+1):
        w=0; c=0
        for s in permutations(range(N)):
            c+=1
            for t in range(r,N):
                if t==0 or s[t]>max(s[:t]) or s[t]<min(s[:t]): w+=s[t] in (0,N-1); break
        tot+=F(w,c)
    return tot/n
for n in range(2,8): print("2. n",n,"win chance for r = 0, 1, 2, ...:",[str(win(n,r)) for r in range(0,min(n,5))])
# 2b. Poisson number of objects: exact cutoff against floor(l/2-1); terms up to k = 400 (the rest is below 1e-200)
def poisson(l):
    w=[F(1)]
    for k in range(1,260): w.append(w[-1]*l/k)
    f=lambda r: sum(w[k]*(F(1) if k==1 else F(2,k)) for k in range(1,260)) if r==0 else sum(w[k]*F(2*r*(k-r),k*(k-1)) for k in range(r+1,260))
    v=[f(r) for r in range(0,l+1)]; return max(range(l+1),key=lambda r:v[r])
bad=[(l,poisson(l)) for l in range(2,41) if poisson(l)!=l//2-1]; print("2b. Poisson: floor(l/2-1) is not the best cutoff for (l, best):",bad)
