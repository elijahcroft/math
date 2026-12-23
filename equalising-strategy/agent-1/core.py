# all-positive (stable) computation of g_k and of the second differences
import numpy as np
from math import comb
def gk(phi,N):
    """phi: list phi[0..N], phi[0]=1. returns g[1..N] (g[0]=0) by the queue recursion"""
    one=type(phi[0])(1)
    A={0:one}            # A_0(c): c points placed at times <=0
    g=[0]*(N+1); g[1]=one
    A=[one]+[0*one]*(N-1)
    for m in range(1,N):
        d=phi[m-1]-phi[m]
        pw=[one]
        for i in range(N): pw.append(pw[-1]*d)
        B=[0*one]*N
        for c in range(m,N):
            s=0*one
            for c1 in range(m-1,c+1):
                s+=comb(c,c1)*A[c1]*pw[c-c1]
            B[c]=s
        A=B
        g[m+1]=A[m]
    return g
def pairs(phi,N):
    """F[n]=n mu_n - n = E #ordered pairs i!=j, i reaches j"""
    g=gk(phi,N)
    F=[0]*(N+1)
    for n in range(1,N+1):
        F[n]=sum(k*(k-1)*comb(n,k)*g[k]*phi[k]**(n-k) for k in range(2,n+1))
    return F
def deltas(phi,N):
    F=pairs(phi,N)
    return [F[n+1]-2*F[n]+F[n-1] for n in range(1,N)],F   # index 0 -> n=1
