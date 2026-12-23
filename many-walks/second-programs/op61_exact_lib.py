# exact: weighted 5-cycle a-b-c-d-e, edge ab weight h, others 1.  C(a,b) vs C(x,x), two walks
from fractions import Fraction as Fr
import itertools, sys
from hit_exact_lib import solve
def cover2(W):
    n=len(W);P=[[Fr(x,sum(r)) for x in r] for r in W];full=(1<<n)-1;val={}
    for m in sorted(range(1,full+1),key=lambda m:-bin(m).count('1')):
        V=[i for i in range(n) if m>>i&1];S=[(i,j) for i in V for j in V]
        if m==full:
            for s in S:val[m,s]=Fr(0)
            continue
        ix={s:i for i,s in enumerate(S)};A=[[Fr(int(i==j)) for j in range(len(S))] for i in range(len(S))];b=[Fr(1)]*len(S)
        for (i,j) in S:
            r=ix[i,j]
            for x in range(n):
                for y in range(n):
                    p=P[i][x]*P[j][y]
                    if p:
                        m2=m|1<<x|1<<y
                        if m2==m:A[r][ix[x,y]]-=p
                        else:b[r]+=p*val[m2,(x,y)]
        for s,x in zip(S,solve(A,b)):val[m,s]=x
    return {(i,j):val[(1<<i)|(1<<j),(i,j)] for i in range(n) for j in range(n)}
