# exact Shapley-Shubik joint power; exhaustive scan of (A, refinement B, m, T)
import sys, itertools
from fractions import Fraction as F
from math import comb, factorial
from functools import lru_cache

@lru_cache(None)
def psmall(C, M, T):
    """prob. that the pivot is one of the M weight-1 players; C = sorted tuple of weights >=2 (any weights ok)"""
    c=len(C); n=M+c
    if M==0: return F(0)
    N={ (0,0):1 }
    for b in C:
        new=dict(N)
        for (q,w),v in N.items():
            new[(q+1,w+b)]=new.get((q+1,w+b),0)+v
        N=new
    tot=F(0)
    for (q,w),v in N.items():
        j=T-1-w
        if 0<=j<=M-1:
            tot+= F(v*(M-j)*comb(M,j), n*comb(n-1,q+j))
    return tot
def joint(parts, m, T):
    """parts: all pieces owned by big players (may include 1s); m genuine small players"""
    C=tuple(sorted(p for p in parts if p>=2)); ones=len(parts)-len(C); M=m+ones
    if M==0: return F(1)
    return 1 - psmall(C,M,T)*F(m,M)

@lru_cache(None)
def partitions(n, mx=None):
    if mx is None: mx=n
    if n==0: return ((),)
    out=[]
    for k in range(min(n,mx),0,-1):
        for p in partitions(n-k,k): out.append((k,)+p)
    return tuple(out)
def refinements(A):
    res={()}
    for a in A:
        res={tuple(sorted(x+p)) for x in res for p in partitions(a)}
    return res
if __name__=="__main__":
    smax=int(sys.argv[1]); mmax=int(sys.argv[2])
    best={}
    cnt=0
    for s in range(2,smax+1):
        for A in partitions(s):
            if max(A)<2: continue
            refs=refinements(A)
            for m in range(0,mmax+1):
                for T in range(1,s+m+1):
                    SA=joint(A,m,T)
                    if SA==0: continue
                    for B in refs:
                        SB=joint(B,m,T); cnt+=1
                        if SB==0: print("ZERO",A,B,m,T); continue
                        r=SA/SB
                        if r>best.get(m,(0,))[0]: best[m]=(r,A,B,T,s)
    print("pairs",cnt)
    for m in sorted(best): 
        r=best[m]; print(m, r[0], float(r[0]), "A",r[1],"B",r[2],"T",r[3], "bound 2-1/(m+1)=",F(2*m+1,m+1))
