# also a mixed test on an asymmetric undirected weighted graph with 5 sites, d arbitrary, r=1/3: exact expansion coefficient
# x'_v = rho(1) * E_v int delta(S_t)dt for the chain with gain rate w, loss rate r*w
from exact1 import *
import random
random.seed(3); n=5
for trial in range(4):
    C=[[Fr(0)]*n for _ in range(n)]
    for i in range(n):
        for j in range(i): C[i][j]=C[j][i]=Fr(random.randint(0,3),40)
    p=[Fr(random.randint(1,9),1) for _ in range(n)]; r=Fr(1,random.randint(2,9)); eps=Fr(1,10**15)
    W=[[C[i][j]*(1-eps*p[i]) if i!=j else Fr(0) for j in range(n)] for i in range(n)]
    for i in range(n): W[i][i]=1-sum(W[i])
    dl=[sum(C[i][j]*(p[j]-p[i]) for j in range(n)) for i in range(n)]
    s,x,T=test(W,r)
    # Green function solve
    m=2**n-2; A=[[Fr(0)]*(m+1) for _ in range(m)]
    for S in range(1,m+1):
        A[S-1][m]=sum(dl[u] for u in range(n) if S>>u&1)
        for y in range(n):
            if S>>y&1: c=r*sum((C[u][y] for u in range(n) if not S>>u&1),Fr(0))
            else: c=sum((C[u][y] for u in range(n) if S>>u&1),Fr(0))
            A[S-1][S-1]+=c; S2=S^1<<y
            if 0<S2<=m: A[S-1][S2-1]-=c
    for k in range(m):
        q=1/A[k][k]; A[k]=[a*q for a in A[k]]
        for i in range(m):
            if i!=k and A[i][k]:
                f=A[i][k]; A[i]=[a-f*b for a,b in zip(A[i],A[k])]
    pred=sum(dl[v]*A[2**v-1][m] for v in range(n))*(1-1/r)/(1-r**-n)
    print('r',r,'S/eps^2',float(s/eps**2),'predicted',float(pred))
