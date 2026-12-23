# a1=k/N>=1/2, a2=1/N, k+2<=N<=2k ; discrete upper bound for r=3 at points j/(N-1); strategy: block at an end, single uniform on gap
from itertools import combinations
from fractions import Fraction as F
import numpy as np
from lp import *
for k in range(2,8):
    for N in range(k+2,2*k+1):
        g=N-k
        D={tuple(1 if x<=j<x+k or j==s else 0 for j in range(N)) for x in range(N-k+1) for s in range(N)}
        D=[d for d in D if sum(d)==k+1]
        out=[]
        st=[(0,s) for s in range(k,N)]+[(g,s) for s in range(g)]
        for r in (1,2,3):
            nm=list(combinations(range(N),r))
            A=[[1 if all(d[p] for p in t) else 0 for t in nm] for d in D]
            B,T=simplex(np.array(A,float),np.ones(len(A)),np.ones(len(nm)))
            z,y,p,q,o1,o2=exact(A,[1]*len(A),[1]*len(nm),B); assert p and q and o1==o2
            # guarantee of the strategy on cells (agents in cells; same cell allowed => fewer distinct cells)
            m=min(F(sum(1 for x,s in st if all(x<=c<x+k or c==s for c in t)),len(st)) for rr in range(1,r+1) for t in combinations(range(N),rr))
            out.append((str(1/o1),str(m)))
        print('k',k,'N',N,'gap',g,out)
