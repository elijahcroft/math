# Finite exact proof for small n and EVERY law: condition on the out-degrees (d_v) of the n+1 people.
# Given d, the target sets are independent uniform d_v-subsets of the other n people.  Dbar(d) = conditional second difference,
# averaged over the removed pair. If Dbar(d) >= 0 for every multiset d of n+1 numbers in 0..n, the conjecture holds for this n, all laws.
from fractions import Fraction as Fr
from math import comb
from itertools import product
from functools import lru_cache
import sys,time
def run(n):
    t0=time.time()
    binom=[[comb(n-b,d) if n-b>=d else 0 for d in range(n+1)] for b in range(n+1)]   # binom[b][d]
    @lru_cache(None)
    def subs(M):
        """list of (M', multiplicity, size) for sub-multisets of count vector M"""
        out=[((),1,0)]
        for c in M:
            out=[(m+(j,),w*comb(c,j),s+j) for (m,w,s) in out for j in range(c+1)]
        return out
    G={}; E={}
    def GE(M):
        """integers: G = #assignments with all of M reaching the root; E = sum over assignments of |Anc(root)|"""
        if M in G: return
        tot=1
        for d,c in enumerate(M): tot*=binom[0][d]**c
        size=sum(M); s=0; e=0
        for (m,w,z) in subs(M):
            if z==size: continue
            if m not in G: GE(m)
            r=w*G[m]
            if r:
                b=binom[z+1]
                for d,c in enumerate(M):
                    k=c-m[d]
                    if k: r*=b[d]**k
                    if not r: break
            s+=r; e+=(z+1)*r
        G[M]=tot-s; E[M]=e+(size+1)*(tot-s)
    def ev(M):       # expectation of |Anc(root)| as Fraction
        GE(M); tot=1
        for d,c in enumerate(M): tot*=binom[0][d]**c
        return Fr(E[M],tot)
    @lru_cache(None)
    def ebar(V,m):   # average of ev over sub-multisets of size m of V
        T=0
        for (M,w,z) in subs(V):
            if z==m: T+=w*ev(M)
        return T/comb(sum(V),m)
    def comps(tot,parts):
        if parts==1: yield (tot,); return
        for i in range(tot+1):
            for r in comps(tot-i,parts-1): yield (i,)+r
    worst=None; neg=0; cnt=0; zero=0
    for V in comps(n+1,n+1):
        D=(n+1)*ebar(V,n)-2*n*ebar(V,n-1)+(n-1)*ebar(V,n-2) if n>=2 else (n+1)*ebar(V,n)-2*n*ebar(V,n-1)
        th=(ebar(V,n)-1)/n
        cnt+=1
        if D<0: neg+=1
        if D==0: zero+=1
        if th>0 and (worst is None or D/th<worst[0]): worst=(D/th,V)
    print('n',n,'multisets',cnt,'negative',neg,'zero',zero,'min Dbar/theta',float(worst[0]),worst[1],'time %.1f'%(time.time()-t0),flush=True)
for n in range(int(sys.argv[1]),int(sys.argv[2])+1): run(n)
