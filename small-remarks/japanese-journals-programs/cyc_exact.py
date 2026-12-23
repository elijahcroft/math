# exact V (Fractions): solve (4I - N) x = e_0 - 1/n, sum x = 0 ; V = x_0.  Modular solve + rational check in Fractions.
from fractions import Fraction as F
import sys
def Vexact(n,i,j):
    # unknown x with x_0=0 first: reduced Laplacian system by Fraction elimination on integer rows (Bareiss)
    A=[[0]*(n) for _ in range(n-1)]
    for v in range(1,n):
        A[v-1][v-1]+=4
        for d in (i,-i,j,-j):
            w=(v+d)%n
            if w: A[v-1][w-1]-=1
        A[v-1][n-1]=-1                      # rhs * n : (e_0 - 1/n)*n at v!=0
    m=n-1; prev=1
    for k in range(m):
        if A[k][k]==0:
            p=next(r for r in range(k+1,m) if A[r][k]); A[k],A[p]=A[p],A[k]
        for r in range(k+1,m):
            a=A[r][k]; Ar=A[r]; Ak=A[k]; pk=Ak[k]
            for c in range(k+1,m+1): Ar[c]=(Ar[c]*pk-a*Ak[c])//prev
            Ar[k]=0
        prev=A[k][k]
    x=[F(0)]*m
    for k in range(m-1,-1,-1): x[k]=(F(A[k][m])-sum(A[k][c]*x[c] for c in range(k+1,m)))/A[k][k]
    x=[F(0)]+[y/n for y in x]; s=sum(x)/n; x=[y-s for y in x]
    for v in range(n): assert 4*x[v]-sum(x[(v+d)%n] for d in (i,-i,j,-j))==(1 if v==0 else 0)-F(1,n)
    return x[0]
if __name__=='__main__':
    for n,a,b in ((39,9,5),(42,16,12),(46,10,7),(47,18,7),(47,13,20),(61,11,23)):
        p,q=Vexact(n,1,a),Vexact(n,1,b); print(n,f'Q1+Q{a}: V={p} se={float(p)**.5:.6f}  Q1+Q{b}: V={q} se={float(q)**.5:.6f}  second better: {q<p}')
