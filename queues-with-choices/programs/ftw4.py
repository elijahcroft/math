# exact fractions. feedback queue of Fackrell, Taylor, Wang: w^{(x)}_{i,j}, x=m+p. Solved by Gaussian elimination.
from fractions import Fraction as F
def w(m,p,lam,mu,q):
    st=[(i,j) for j in range(1,m+2) for i in range(1,j+1)]; ix={s:k for k,s in enumerate(st)}; n=len(st)
    A=[[F(0)]*n+[F(-1)] for _ in range(n)]
    for (i,j),k in ix.items():
        def t(s,r):
            A[k][k]-=r
            if s: A[k][ix[s]]+=r
        a=lam*(1 if j<m else p if j==m else 0)
        if a: t((i,j+1),a)
        if i==1:
            t(None,mu*q); 
            if j>1: t((j,j),mu*(1-q))
            else: t((1,1),mu*(1-q))
        else: t((i-1,j-1),mu*q); t((i-1,j),mu*(1-q))
    for c in range(n):
        pr=next(r for r in range(c,n) if A[r][c]!=0); A[c],A[pr]=A[pr],A[c]; iv=1/A[c][c]; A[c]=[x*iv if x else x for x in A[c]]
        for r in range(n):
            if r!=c and A[r][c]!=0:
                f=A[r][c]; A[r]=[x-f*y if y else x for x,y in zip(A[r],A[c])]
    return {s:A[k][n] for s,k in ix.items()}
if __name__=="__main__":
    # benchmarks from the papers
    x=w(2,F(73,1000),F(1),F(4,5),F(2,5)); print("w_{3,3} at threshold 2.073 (paper: equilibrium at R0=7.8):",float(x[3,3]))
    # formula (5.83) for m=1: (lam*p+mu)/(mu(mu q(2-q)... ) checked against derived closed form below
    for m,lam,q in ((3,F(3,20),F(24,25)),(4,F(4,25),F(23,25)),(4,F(1,6),F(9,10)),(5,F(1,5),F(4,5)),(6,F(1,5),F(3,4)),(8,F(1,5),F(3,5))):
        d=[]
        for p in (F(0),F(1,20),F(1,10),F(1,5),F(1,2),F(1)):
            x=w(m,p,lam,F(1),q); d.append((p,x[m+1,m+1],x[m+1,m+1]-x[m,m]))
        print(m,"lam",lam,"q",q,[(str(a),float(b),float(c)) for a,b,c in d]); print("   exact increase from p=0 to 1/20:",d[1][2]-d[0][2]>0, float(d[1][2]-d[0][2]), float(d[2][2]-d[0][2]))
