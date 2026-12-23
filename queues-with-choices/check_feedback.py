# own exact check of the feedback queue (Fackrell, Taylor, Wang 2021): expected time to success w_j for a customer joining at position j.
# arrivals join while at most m-1 customers are present (position <= m); at position m+1 they join with probability p.
from fractions import Fraction as F
def w(m,lam,mu,q,p):
    st=[(i,n) for n in range(1,m+2) for i in range(1,n+1)]; ix={s:k for k,s in enumerate(st)}; N=len(st)
    A=[[F(0)]*(N+1) for _ in range(N)]
    for (i,n),k in ix.items():
        A[k][N]=F(1)
        def go(t,r):
            A[k][k]+=r
            if t: A[k][ix[t]]-=r
        if n<m: go((i,n+1),lam)
        elif n==m and p: go((i,n+1),lam*p)
        if i==1: go(None,mu*q); go((n,n),mu*(1-q))
        else: go((i-1,n-1),mu*q); go((i-1,n),mu*(1-q))
    for c in range(N):
        r0=next(r for r in range(c,N) if A[r][c]!=0); A[c],A[r0]=A[r0],A[c]; iv=1/A[c][c]; A[c]=[v*iv for v in A[c]]
        for r in range(N):
            if r!=c and A[r][c]!=0: f=A[r][c]; A[r]=[a-f*b for a,b in zip(A[r],A[c])]
    return {j:A[ix[(j,j)]][N] for j in range(1,m+2)}
def pt(m,lam,mu,q,p): v=w(m,lam,mu,q,p); return v[m+1],v[m+1]-v[m]   # reward R0 at which position m+1 is indifferent; payoff at position m
a=pt(3,F(1,10),F(1),F(99,100),F(1,1000)); b=pt(3,F(1,10),F(1),F(99,100),F(1,50))
print("m=3: R0",float(a[0]),"->",float(b[0]),"payoff rises by",float(b[1]-a[1]),"|",a[1],"|",b[1])
a=pt(8,F(1,5),F(1),F(3,5),F(0)); b=pt(8,F(1,5),F(1),F(3,5),F(1,20)); print("m=8:",float(a[1]),"->",float(b[1]), b[1]>a[1], b[0]>a[0])
for m in (1,2):
    ok=True
    for lam in (F(1,10),F(1,2),F(1),F(3)):
        for q in (F(1,5),F(1,2),F(9,10),F(99,100)):
            v=[pt(m,lam,F(1),q,F(t,5))[1] for t in range(6)]; ok&=all(x>y for x,y in zip(v,v[1:]))
    print("m =",m,"payoff always falls, as the authors proved:",ok)
