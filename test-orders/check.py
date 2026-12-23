# own check of a printed precedence theorem (exact fractions)
import random,time
from fractions import Fraction as F
from itertools import permutations,product,combinations
from functools import lru_cache
rnd=random.Random(41)
# 1. tests in a row, stop at the first failure, precedence (Rostami, Creemers, Wei, Leus, Theorem 2)
def prod(p,X):
    r=F(1)
    for x in X: r*=p[x]
    return r
def cost(c,p,seq):
    t=F(0); q=F(1)
    for x in seq: t+=q*c[x]; q*=p[x]
    return t
def orders(X,B): return [s for s in permutations(sorted(X)) if all(not (B[s[b]]&set(s[a:])-{s[b]}) or not any(y in B[s[b]] for y in s[b+1:]) for a in (0,) for b in range(len(s)))]
def CF(c,p,B,X): return min(cost(c,p,s) for s in orders(X,B)) if X else F(0)
def closure(n,E):
    B=[set() for _ in range(n)]
    for j in range(n):
        for i in range(j):
            if (i,j) in E: B[j]|={i}|B[i]
    return B
def theorem(c,p,B,i,j,repaired):
    n=len(c); N=set(range(n)); A=[{y for y in N if x in B[y]} for x in N]; Bi,Bj,Ai,Aj=B[i],B[j],A[i],A[j]
    lam=CF(c,p,B,Bi-Bj if repaired else Bi)
    free=sorted(N-({i,j}|Bi|Bj|Ai|Aj)); th=F(0)
    for k in range(len(free)+1):
        for G in combinations(free,k):
            G=set(G)
            if all((B[x]-Bi-Bj)<=G for x in G) : th=max(th,CF(c,p,B,G))
    L=c[j]*(1-p[i])*prod(p,N-({i,j}|Ai|Aj)); R=(c[i]*prod(p,Bi|Bj)+prod(p,Bj)*lam)*(1-p[j]*prod(p,N-({i,j}|Bi|Bj|Ai)))+prod(p,Bi|Bj)*th*max(F(0),p[i]-p[j]*prod(p,Aj))
    return L>=R,L,R
c=[F(1),F(10),F(1),F(4)]; p=[F(1,10),F(9,10),F(1,2),F(1,2)]; B=[set(),set(),{0,1},{0}]
print("1. example: condition",theorem(c,p,B,2,3,False),"| repaired",theorem(c,p,B,2,3,True)); S=orders(range(4),B)
print("   best order",min((cost(c,p,s),s) for s in S),"| best with i before j",min((cost(c,p,s),s) for s in S if s.index(2)<s.index(3)))
t0=time.time(); use=bad=use2=bad2=0
while time.time()-t0<70:
    n=rnd.choice([4,4,5]); E={(a,b) for a in range(n) for b in range(a+1,n) if rnd.random()<.45}; B=closure(n,E); c=[F(rnd.choice([1,1,2,3,5,8,10])) for _ in range(n)]; p=[F(rnd.randint(1,9),10) for _ in range(n)]
    T=None
    for i in range(n):
        for j in range(n):
            if i==j or i in B[j] or j in B[i]: continue
            a=theorem(c,p,B,i,j,False)[0]; b=theorem(c,p,B,i,j,True)[0]
            if not (a or b): continue
            if T is None: T=[(cost(c,p,s),s) for s in orders(range(n),B)]; m=min(T)[0]
            ok=any(v==m and s.index(i)<s.index(j) for v,s in T)
            if a: use+=1; bad+=not ok
            if b: use2+=1; bad2+=not ok
print("   random: printed condition used",use,"times, wrong",bad,"| repaired used",use2,"times, wrong",bad2)
