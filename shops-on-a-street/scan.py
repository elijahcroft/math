import sys
from eq1 import *
def uniform(n): return [F(2*i-1,2) for i in range(1,n+1)],F(n)
def pairs(n):
    N=n if n%2==0 else n+1; k=N//2
    s=[F(2*((j+1)//2)-1) for j in range(1,N+1)]
    if n%2: del s[k]      # remove s_{k+1}
    return s,F(N)
def table(s,M,a,near=None):
    n=len(s); b,_=equilibrium(s,a,M); assert check(s,a,M,b)==0; L=loads(b,M); out=[]
    for i in range(n):
        o=s[:i]+s[i+1:]; best=None
        for k in range(n):
            if near is not None and abs(k-i)>near and k not in(0,n-1): continue
            r=gap_max(o,k,a,M)
            if r is None: continue
            f=r[0]/L[i]
            if best is None or f>best[0]: best=(f,k+1,r[1],r[0],L[i])
        out.append(best)
    return out
if __name__=='__main__':
    for n in (4,5,6,7,8,9,10,11,12,13,15):
        for name,cf in (('unif',uniform),('pair',pairs)):
            s,M=cf(n)
            for a in (F(1,50),F(1,4),F(1,2),F(3,4),F(9,10),F(49,50)):
                T=table(s,M,a,near=2); m=max(t[0] for t in T); c=max(T[0][0],T[1][0]) if name=='pair' else max(T[0][0],T[-1][0])
                print(n,name,a,'HOLDS' if c==m else 'FAILS', float(c),float(m),[ (i+1,t[1],float(t[2])) for i,t in enumerate(T) if t[0]==m], flush=True)
