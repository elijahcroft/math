# Exact check: a stronger pull can make the mean-field Ising chain settle faster when there is an outside field.
from fractions import Fraction as F
from itertools import product, combinations
import random
def positives(M):                      # number of positive eigenvalues of a symmetric rational matrix (congruence)
    M=[r[:] for r in M]; n=len(M); pos=0; act=list(range(n))
    while act:
        p=next((i for i in act if M[i][i]!=0),None)
        if p is None:
            q=next(((i,j) for i in act for j in act if i<j and M[i][j]!=0),None)
            if q is None: break
            i,j=q
            for c in range(n): M[i][c]+=M[j][c]
            for c in range(n): M[c][i]+=M[c][j]
            p=i
        d=M[p][p]; pos+=d>0; act.remove(p)
        for i in act:
            f=M[i][p]/d
            if f:
                for c in range(n): M[i][c]-=f*M[p][c]
        for i in act: M[p][i]=F(0)
    return pos
def ising(n,E,h2):                     # E[(i,j)]=exp(2J_ij), h2[i]=exp(2H_i); returns DP and D for the chain "pick a spin, redraw it"
    S=list(product((0,1),repeat=n)); ix={s:i for i,s in enumerate(S)}
    def w(s):                          # weight up to a constant: product exp(2J) for equal pairs, exp(2H) for plus spins
        v=F(1)
        for (i,j),e in E.items():
            if s[i]==s[j]: v*=e
        for i in range(n):
            if s[i]: v*=h2[i]
        return v
    W=[w(s) for s in S]; N=len(S); A=[[F(0)]*N for _ in S]
    for s in S:
        a=ix[s]
        for i in range(n):
            t=ix[s[:i]+(1-s[i],)+s[i+1:]]; f=W[a]*W[t]/(W[a]+W[t])/n
            A[a][t]+=f; A[a][a]+=W[a]/n-f
    return A,W
def above(n,E,h2,c):
    A,W=ising(n,E,h2); return positives([[A[i][j]-(c*W[i] if i==j else 0) for j in range(len(W))] for i in range(len(W))])
def lam2(n,E,h2,steps=22):
    lo,hi=F(0),F(1)
    for _ in range(steps):
        m=(lo+hi)/2
        if above(n,E,h2,m)>=2: lo=m
        else: hi=m
    return float(lo)
K=lambda n,e:{(i,j):F(e) for i,j in combinations(range(n),2)}
print('4 spins, exp(2H)=55:',[(str(e),round(lam2(4,K(4,e),[F(55)]*4),6)) for e in (F(1),F(2),F(3),F(6))])
print('eigenvalues above 0.755 at exp(2J)=2 and 3:',above(4,K(4,2),[F(55)]*4,F(755,1000)),above(4,K(4,3),[F(55)]*4,F(755,1000)))
print('no field, 4 spins:',[(str(e),round(lam2(4,K(4,e),[F(1)]*4),6)) for e in (F(1),F(2),F(3),F(6))])
print('two spins, H=2J, n(1-lam2):',[(e,round(2*(1-lam2(2,K(2,e),[F(e)**2]*2)),4)) for e in (2,4,10)])
print('path of 3 with field 20:',[(e,round(3*(1-lam2(3,{(0,1):F(100),(1,2):F(e)},[F(20)]*3)),5)) for e in (1,2,10)])
