# structural tests for a proof. all-offer values U_r(H), psi; monotonicities
import sys; sys.path.insert(0,'code')
from sec1 import *
def allU(q,num=float):
    n=len(q); v,D,B=solve(q,num)
    U=[None]*(n+1); U[n]=[num(0)]*(1<<n); G=[None]*(n+1)
    for r in range(n,0,-1):
        W=[];g=[]
        for H in range(1<<(r-1)):
            off=num(r)/n*B[r-1][H]+U[r][shift(H,1)|1]; pas=U[r][shift(H,1)]
            g.append((pas-U[r][shift(H,1)|1]))   # loss if offered now
            W.append((off+sum(U[r][shift(H,i)] for i in range(2,r+1)))/r)
        U[r-1]=W; G[r]=g
    return U,G,B,D
