# threshold policies 'low iff inactive<=n' : exact fractions for small N ; floats for larger
from fractions import Fraction as F
import numpy as np
from hw_mdp import solve
def exact(N,la,muh,lah,polf):
    st=[(i,h) for i in range(N+1) for h in range(N-i+1)]; ix={s:k for k,s in enumerate(st)}; n=len(st)
    A=[[F(0)]*(n+1) for _ in range(n)]
    for (i,h) in st:
        k=ix[i,h]; l=N-i-h
        def t(s,r):
            A[ix[s]][k]+=r; A[k][k]-=r
        if h: t((i+1,h-1),h*lah)
        if l: t((i+1,h),l*la)
        if i:
            a=polf(i,h); t((i-1,h+a), muh if a else F(1))
    A[-1]=[F(1)]*(n+1)
    for c in range(n):
        p=next(r for r in range(c,n) if A[r][c]!=0); A[c],A[p]=A[p],A[c]; iv=1/A[c][c]; A[c]=[x*iv if x else x for x in A[c]]
        for r in range(n):
            if r!=c and A[r][c]!=0:
                m=A[r][c]; A[r]=[x-m*y if y else x for x,y in zip(A[r],A[c])]
    pi=[r[n] for r in A]
    return sum(pi[ix[s]]*(N-s[0]) for s in st)   # mean number of active customers
if __name__=="__main__":
    for N,la,c in ((3,F(5),F(4)),(4,F(1,2),F(2)),(4,F(1),F(2)),(5,F(1,2),F(2)),(6,F(3,10),F(2))):
        r=[exact(N,la,c,c*la,lambda i,h,n=n:1 if i>n else 0) for n in range(N+1)]
        print("N",N,"la",la,"c",c,[round(float(x),7) for x in r],"best n",max(range(N+1),key=lambda j:r[j]), r[1] if N<=4 else '', r[2] if N<=4 else '')
    x=exact(3,F(5),F(4),F(20),lambda i,h:0 if (i==1 or (i,h)==(2,1)) else 1); print("N=3 mixed policy",x,float(x))
    for N in (6,8,10,12):
        for la in (0.1,0.3,0.5):
            for c in (1.5,2,4):
                g0,g,p=solve(N,la,c)
                nlow=[max([i for i in range(1,N+1) if (i,h) in p and p[i,h]==0],default=0) for h in range(N)]
                print(N,la,c,"1-g0",1-g0,"1-g",1-g,"largest i with low, per h",nlow)
