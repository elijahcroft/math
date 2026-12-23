# Program 1 (exact, full 2^N subset chain, no lumping): sign(x_s-x_n)=sign(s(1-p)-n(1-q)); also ordering at all states; e^W statements numerically
from fractions import Fraction as F
import random, math
from item1_formulas_lib import W, solve
random.seed(11)
def fix_full(M,r):
    N=len(M); K=1<<N; idx=list(range(1,K-1)); pos={S:i for i,S in enumerate(idx)}
    A=[[F(0)]*len(idx) for _ in idx]; b=[F(0)]*len(idx)
    for S in idx:
        i=pos[S]; tot=F(0)
        for x in range(N):
            for y in range(N):
                if M[x][y]==0 or (S>>x&1)==(S>>y&1): continue
                rate=M[x][y]*(r if S>>x&1 else 1)
                T=S|1<<y if S>>x&1 else S&~(1<<y); tot+=rate
                if T==K-1: b[i]+=rate
                elif T: A[i][pos[T]]-=rate
        A[i][i]+=tot
    f=solve(A,b); return lambda S:F(0) if S==0 else F(1) if S==K-1 else f[pos[S]]
cases=0; eq=0
for (s,n) in [(1,2),(2,1),(1,3),(2,2),(3,1),(2,3),(3,2),(1,4),(4,1)]:
    for rep in range(5 if s+n<5 else 2):
        p=F(0) if s==1 else F(random.randint(0,9),10); q=F(0) if n==1 else F(random.randint(0,9),10)
        for r in (F(1,5),F(1),F(3,2),F(7)):
            f=fix_full(W(s,n,p,q),r); c=s*(1-p)-n*(1-q); sg=lambda x:(x>0)-(x<0)
            Sset=lambda i,j:((1<<i)-1)|(((1<<j)-1)<<s)
            for i in range(s):
                for j in range(n):
                    d=f(Sset(i+1,j))-f(Sset(i,j+1)); assert sg(d)==sg(c),(s,n,p,q,r,i,j,d)
            cases+=1; eq+= c==0
print('all signs right in',cases,'parameter sets (exact), of which isothermal:',eq)
