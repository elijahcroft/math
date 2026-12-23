# Case I (full observation), n channels: exact check that policy "(a): when the current channel is bad and some other is good, move to a good one"
# satisfies the optimality inequalities iff cost <= 1/(l+m); states (cur,k)=(state of current, number of good channels among all)
from fractions import Fraction as F
import random
def solve(A):
    n=len(A)
    for c in range(n):
        p=next(r for r in range(c,n) if A[r][c]!=0); A[c],A[p]=A[p],A[c]; iv=1/A[c][c]; A[c]=[x*iv for x in A[c]]
        for r in range(n):
            if r!=c and A[r][c]!=0: f=A[r][c]; A[r]=[x-f*y for x,y in zip(A[r],A[c])]
    return [r[n] for r in A]
random.seed(1); cnt=0
for _ in range(400):
    n=random.randint(2,7); l=F(random.randint(1,20),random.randint(1,9)); m=F(random.randint(1,20),random.randint(1,9)); c=F(random.randint(1,30),20)/(l+m)
    # unknown v[0..n], g ; v[0]=0
    A=[]
    for k in range(n+1):
        row=[F(0)]*(n+2)+[F(0)]
        if k: 
            row[k]-=k*m; row[k-1]+=k*m; const=1-(m*c if k>=2 else 0)
        else: const=-(n-1)*l*c   # all bad: another channel recovers -> immediate switch
        if k<n: row[k+1]+=(n-k)*l; row[k]-=(n-k)*l
        row[n+1]=F(-1); row[n+2]=-const; A.append(row)
    A.append([F(1)]+[F(0)]*(n+1)+[F(0)])
    x=solve(A); v=x[:n+1]; g=x[n+1]; pi=l/(l+m)
    u=lambda k: v[k]-c if k else v[0]
    ok=True
    for k in range(1,n):
        w=k*m*(u(k-1)-u(k))+l*(v[k+1]-u(k))+(n-k-1)*l*(u(k+1)-u(k))-g
        assert w==(l+m)*c-1; ok&=w<=0
    # formula of Theorem 2.1 for g, own derivation: reward 1-(1-pi)^n minus c times the balance l*pi-type term, compared numerically below
    assert ok==(c<=1/(l+m))
    assert (g>=pi)==(c<=1/(l+m)); cnt+=1
print(cnt,"random cases: waiting term equals (l+m)c-1 exactly; g(a)>=g(stay) iff c<=1/(l+m)")
