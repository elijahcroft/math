# Best-or-Worst problem with N uniform on 1..n (Bayon et al., arXiv:1809.06390). exact
from fractions import Fraction as F
from itertools import permutations
from math import factorial
def full(n):
    """true optimum over ALL strategies: DP on r (a relatively extreme r-th object; ranks independent). also the optimal rule"""
    # state after rejecting r objects, knowing N>=r+1: value W(r)= prob success & N>r, unnormalised by 1/n
    # accept r-th nice: sum_{k>=r} (1/n)*s(r,k), s = r/k for r>=2, s(1,1)=1, s(1,k)=2/k
    acc=[None]+[sum((F(r,k) if r>1 else (F(1) if k==1 else F(2,k))) for k in range(r,n+1))/n for r in range(1,n+1)]
    # C(r): success prob (joint) from rejecting r-th, before seeing whether N>r ; next is nice with prob 2/(r+1) (indep.)
    C=[F(0)]*(n+2); rule=[None]*(n+1)
    for r in range(n,0,-1):
        # C[r] known (reject r). C[r-1]= value of reaching r-th object: nice prob q
        q=F(1) if r==1 else F(2,r)
        rule[r]=acc[r]>=C[r]
        C[r-1]=q*max(acc[r],C[r])+(1-q)*C[r]
    return C[0],rule
def FU(r,n): return sum(F(2*r*(k-r),k*(k-1)*n) for k in range(r+1,n+1))
def brute(n,cut):
    s=F(0)
    for k in range(1,n+1):
        w=0
        for p in permutations(range(k)):
            for t in range(cut,k):
                pre=p[:t+1]
                if p[t] in (min(pre),max(pre)): w+=p[t] in (0,k-1); break
        s+=F(w,factorial(k)*n)
    return s
bad=[]
for n in range(1,61):
    v,rule=full(n); acc_from=next(r for r in range(1,n+1) if rule[r]); thr=all(rule[r] for r in range(acc_from,n+1))
    c0=(2*sum(F(1,k) for k in range(1,n+1))-1)/n
    M=max(range(1,n+1),key=lambda r:FU(r,n)) if n>1 else 0; P=FU(M,n) if n>1 else F(0)
    if n<=22 or n>58: print(n,'true cutoff',acc_from-1,'threshold',thr,'true P',float(v),'| paper M',M,'paper P',float(P),'cut0',float(c0), v==max(c0,P))
    if n<=6: print('   brute',[str(brute(n,c)) for c in range(n)], 'FU',[str(FU(c,n)) for c in range(1,n)],'true',v)
    if M!=acc_from-1: bad.append(n)
    assert v==max(c0,P)
print('n where the paper M(n) (max over r>=1) is not optimal:',bad)
