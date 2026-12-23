# discrete necessary condition on N points j/(N-1): Defender covers k consecutive + 1 point
import sys, numpy as np
from fractions import Fraction as F
from lp import *
def disc(N,k,ex=False):
    P=0; Sg=0; i=1
    while N-i*k>0: Sg+=N-i*k; i+=1
    D=set()
    for x in range(N-k+1):
        for s in range(N): D.add(tuple(1 if x<=j<x+k or j==s else 0 for j in range(N)))
    D=[d for d in D if sum(d)==k+1]; D=[d for d in D if d<=d[::-1]]
    cols=[];nm=[]
    for y in range((N+1)//2): cols.append([F(d[y]+d[N-1-y],2)*F(N,k+1) for d in D]); nm.append((y,))
    for y in range(N):
        for z in range(y+1,N):
            if (N-1-z,N-1-y)<(y,z): continue
            cols.append([F(d[y]*d[z]+d[N-1-y]*d[N-1-z],2)*Sg for d in D]); nm.append((y,z))
    A=[list(r) for r in zip(*cols)]
    B,T=simplex(np.array(A,float),np.ones(len(A)),np.ones(len(nm)))
    v=1/T[-1,-1]
    if ex:
        z,y,p,q,o1,o2=exact(A,[1]*len(A),[1]*len(nm),B); v=(1/o1,p and q and o1==o2,[(nm[j],w/o1) for j,w in enumerate(z) if w])
    return Sg,len(D),v
if __name__=='__main__':
    for k in (2,3,4,5):
        for N in range(2*k+1,19):
            Sg,n,v=disc(N,k); print('k',k,'N',N,'N mod k',N%k,'v2=1/%d'%Sg,'joint',round(v,6))
