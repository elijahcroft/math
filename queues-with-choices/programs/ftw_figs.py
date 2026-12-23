# recheck of the figures quoted in SCOUT.md section 4, by an own tagged-customer computation with exact fractions
from fractions import Fraction as F
def solve(A):
    n=len(A)
    for c in range(n):
        p=next(r for r in range(c,n) if A[r][c]!=0); A[c],A[p]=A[p],A[c]; iv=1/A[c][c]; A[c]=[x*iv for x in A[c]]
        for r in range(n):
            if r!=c and A[r][c]!=0: f=A[r][c]; A[r]=[x-f*y for x,y in zip(A[r],A[c])]
    return [r[n] for r in A]
def w(m,p,l,q,mu=F(1)):
    # state (i,n): tagged at position i of n; arrivals join if n+1<=m, with prob p if n+1==m+1
    N=m+1; S=[(i,n) for n in range(1,N+1) for i in range(1,n+1)]; ix={s:k for k,s in enumerate(S)}; A=[]
    for i,n in S:
        a=l*(1 if n+1<=m else p if n+1==m+1 else 0)
        row=[F(0)]*(len(S)+1); row[ix[i,n]]+=mu+a; row[-1]=F(1)
        if a: row[ix[i,n+1]]-=a
        if i==1: row[ix[n,n]]-=mu*(1-q)
        else:
            row[ix[i-1,n-1]]-=mu*q; row[ix[i-1,n]]-=mu*(1-q)
        A.append(row)
    x=solve(A); return lambda i,n:x[ix[i,n]]
def D(m,p,l,q): v=w(m,p,l,q); return v(m+1,m+1)-v(m,m)
for m,l,q,p0,p1 in ((3,F(1,10),F(99,100),F(1,1000),F(1,50)),(4,F(1,6),F(9,10),F(0),F(1,20)),(4,F(1,6),F(9,10),F(1,100),F(1,20)),(8,F(1,5),F(3,5),F(0),F(1,10))):
    a,b=D(m,p0,l,q),D(m,p1,l,q); print(m,l,q,p0,p1,float(a),float(b),"change %.4e"%float(b-a), (a,b) if m==3 else "")
