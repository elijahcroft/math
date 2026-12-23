# exact integers: is P(Bin(n,p) >= c n) strictly decreasing along the n with c n integer?  c=a/m lowest terms, p = P/Q <= c
import sys,time
from math import gcd,comb
def tail(n,k,P,Q):                 # numerator of the tail over Q^n
    s=0;t=comb(n,k)*P**k*(Q-P)**(n-k)
    for j in range(k,n+1):
        s+=t
        if j<n: t=t*(n-j)*P//((j+1)*(Q-P)) if Q>P else 0
    return s
t0=time.time();N=0;bad=0
for m in range(1,61):              # the conjecture itself: p=1/2, c in [1/2,1], all n <= 400
    for a in range((m+1)//2,m+1):
        if gcd(a,m)>1: continue
        prev=None
        for t in range(1,400//m+1):
            v=tail(m*t,a*t,1,2)
            if prev is not None: N+=1; bad+=not v<prev<<m
            prev=v
print('p=1/2, c>=1/2: neighbouring pairs',N,'violations',bad,round(time.time()-t0,1),'s')
for lo,name in ((True,'c>=1/2, p<=c'),(False,'c<1/2, p<=c (not claimed)')):
    N=bad=0;ex=None
    for m in range(2,13):
        for a in range(1,m+1):
            if gcd(a,m)>1 or (2*a>=m)!=lo: continue
            for Q in (7,12,30):
                for P in range(1,Q):
                    if P*m>a*Q: break
                    prev=None
                    for t in range(1,96//m+1):
                        v=tail(m*t,a*t,P,Q)
                        if prev is not None:
                            N+=1
                            if not v<prev*Q**m: bad+=1; ex=ex or (a,m,P,Q,t)
                        prev=v
    print(name,'pairs',N,'violations',bad,ex,round(time.time()-t0,1),'s')
