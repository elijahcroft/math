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
for h in (4,5,8):
    n=5;W=[[0]*5 for _ in range(5)]
    for i in range(5):W[i][(i+1)%5]=W[(i+1)%5][i]=1
    W[0][1]=W[1][0]=h
    C=cover2(W);same=[C[i,i] for i in range(5)];ms=max(same);mx=max(C.values())
    print("h",h,"same-start:",[round(float(x),6) for x in same],"C(0,1)=",round(float(C[0,1]),8),"max same",round(float(ms),8),"ratio-1",float(C[0,1]/ms-1),"strict",C[0,1]>ms, "argmax",[s for s in C if C[s]==mx]);
    if h==5:print("C(0,1) =",C[0,1],"\nC(0,0) =",C[0,0],"\ndifference =",C[0,1]-C[0,0])
