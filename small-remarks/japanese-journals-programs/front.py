from fractions import Fraction as F
import numpy as np
from itertools import combinations
from lp import *
def joint(N,k,t1,t2):
    D={tuple(1 if x<=j<x+k or j==s else 0 for j in range(N)) for x in range(N-k+1) for s in range(N)}
    D=[d for d in D if sum(d)==k+1]
    nm=[(j,) for j in range(N)]+list(combinations(range(N),2))
    A=[[(F(d[t[0]])/t1 if len(t)==1 else F(d[t[0]]*d[t[1]])/t2) for t in nm] for d in D]
    B,T=simplex(np.array(A,float),np.ones(len(A)),np.ones(len(nm)))
    z,y,p,q,o1,o2=exact(A,[1]*len(A),[1]*len(nm),B); assert p and q and o1==o2
    return 1/o1,[(d,w/o2) for d,w in zip(D,y) if w]
for t in [(F(3,7),F(1,9)),(F(5,12),F(1,9)),(F(3,7),F(2,21)),(F(2,5),F(2,15))]:
    v,s=joint(7,2,*t); print('targets',*t,'joint factor',v)
    if v==1:
        for d,w in s: print('   ',''.join(map(str,d)),w)
# triples for long cables
bad=0;cnt=0
for g in range(2,9):
    for k in range(g,12):
        N=k+g
        T=[{s,s+1,s+k+1} for s in range(g-1)]+[{j,j+k,j+k+1} for j in range(g-1)]+[{g-1,N-2,N-1},{0,1,k}]
        assert all(len(t)==3 and max(t)<N for t in T) and len({frozenset(t) for t in T})==2*g
        for x in range(N-k+1):
            for s in range(N):
                C=set(range(x,x+k))|{s}; c=sum(t<=C for t in T); cnt+=1; bad+=c>1
        P=[{j,j+k} for j in range(g)]
        assert all(sum(p<=set(range(x,x+k))|{s} for p in P)<=1 for x in range(N-k+1) for s in range(N))
print('long cables: placements',cnt,'covering two of the 2g triples:',bad)
