# Exact check of Conjectures 6.2 and 6.3 of Voorhees-Ryder (Fractions; full N x N matrix, no lumping)
from fractions import Fraction as F
import itertools, math
def W(s,n,p,q):
    N=s+n
    M=[[F(0)]*N for _ in range(N)]
    for i in range(N):
        for j in range(N):
            if i==j: continue
            if i<s and j<s: M[i][j]=p/(s-1)
            elif i<s: M[i][j]=(1-p)/n
            elif j<s: M[i][j]=(1-q)/s
            else: M[i][j]=q/(n-1)
    assert all(sum(r)==1 for r in M)
    return M
def solve(A,b):
    n=len(A); A=[r[:]+[x] for r,x in zip(A,b)]
    for c in range(n):
        k=next(i for i in range(c,n) if A[i][c]!=0)
        A[c],A[k]=A[k],A[c]
        iv=1/A[c][c]; A[c]=[x*iv for x in A[c]]
        for i in range(n):
            if i!=c and A[i][c]!=0:
                f=A[i][c]; A[i]=[x-f*y for x,y in zip(A[i],A[c])]
    return [r[-1] for r in A]
