# Exact NNI difference D(n1,n2,n3,n4,k) = l(A_k(T),T') - l(A_k(T),T), using Steel-Charleston counts.
# T: edge e=uv, u joins T1,T2 ; v joins T3,T4.  T': swap T2,T4 -> (T1,T4 | T3,T2).
import sys
from math import comb
from functools import lru_cache
A,B,AB=1,2,3
def N(S,n,k):
    if k<0 or k>n-1: return 0
    if k==0: return 1 if S!=AB else 0
    if n-k-1<0: return 0
    if S==AB: return comb(n-k-1,k-1)*2**k
    return comb(n-k-1,k)*2**k
def fj(X,Y):
    return (X&Y,0) if X&Y else (X|Y,1)
def cost(S1,S2,S3,S4):
    x,c1=fj(S1,S2); y,c2=fj(S3,S4); z,c3=fj(x,y); return c1+c2+c3
def poly(S,n,kmax): return [N(S,n,k) for k in range(kmax+1)]
def mul(p,q,kmax):
    r=[0]*(kmax+1)
    for i,a in enumerate(p):
        if a:
            for j,b in enumerate(q):
                if i+j>kmax: break
                r[i+j]+=a*b
    return r
def D(ns,kmax):
    # returns list over k of (D_k, |A_k|)
    P=[{S:poly(S,n,kmax) for S in (A,B,AB)} for n in ns]
    Dk=[0]*(kmax+1); Ck=[0]*(kmax+1)
    for S1 in (A,B,AB):
     for S2 in (A,B,AB):
      p12=mul(P[0][S1],P[1][S2],kmax)
      for S3 in (A,B,AB):
       p123=mul(p12,P[2][S3],kmax)
       for S4 in (A,B,AB):
        c=cost(S1,S2,S3,S4); c2=cost(S1,S4,S3,S2)
        p=mul(p123,P[3][S4],kmax)
        for k in range(kmax+1-c):
            Ck[k+c]+=p[k]
            Dk[k+c]+=p[k]*(c2-c)
    return Dk,Ck
if __name__=="__main__":
    nmax=int(sys.argv[1])
    worst={}
    for n in range(4,nmax+1):
        kmax=n//2+1
        first_bad=None
        for n1 in range(1,n//4+1):
          for n2 in range(n1,n):   # wlog n1 smallest; orderings matter: swap T2,T4 ; consider all with n1=min
            for n3 in range(n1,n-n1-n2):
                n4=n-n1-n2-n3
                if n4<n1: continue
                Dk,Ck=D((n1,n2,n3,n4),kmax)
                for k in range(1,kmax+1):
                    if Ck[k]>0 and Dk[k]<=0:
                        if first_bad is None or k<first_bad[0]:
                            first_bad=(k,(n1,n2,n3,n4),Dk[k],Ck[k])
        print(n,first_bad, "conj1 requires k<=",(n-1)//4, "conj2 k<=",(n-3)//3,flush=True)
