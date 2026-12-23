# Tests of the derivative lemma (T2) and the D-criterion (T3)
from core import *
import random, core
random.seed(7)
def inv(M):
    n=len(M); A=[row[:]+[F(int(i==j)) for j in range(n)] for i,row in enumerate(M)]
    for c in range(n):
        p=next(r for r in range(c,n) if A[r][c]!=0); A[c],A[p]=A[p],A[c]
        d=A[c][c]; A[c]=[v/d for v in A[c]]
        for r in range(n):
            if r!=c and A[r][c]!=0:
                f=A[r][c]; A[r]=[a-f*b for a,b in zip(A[r],A[c])]
    return [row[n:] for row in A]
def Gmat(c,g):
    N=len(c); M=[[F(0)]*N for _ in range(N)]
    for i in range(N):
        M[i][i]=2*g+c[i]
        if i>0: M[i][i-1]=-g
        if i<N-1: M[i][i+1]=-g
    return inv(M)
def rho(cs,g):
    r=F(0)
    for c in cs: r=1/(2+F(c)/g-r)
    return r
# T3: D_k>0 <=> rho_L(c_1..c_{k-2}) + c_k/g < rho_R(c_{k+1}..) + c_{k-1}/g
cnt=0
for _ in range(3000):
    n=random.randint(3,9); g=F(random.randint(1,400),random.randint(1,40))
    c=[random.choice([0,2]) for _ in range(n-1)]
    G=Gmat(c,g)
    assert all(G[i][j]>0 and G[i][j]<=G[j][j] for i in range(n-1) for j in range(n-1))
    for k in range(2,n):       # ranks 2..n-1 (1-based); D_k = G_kk - G_{k-1,k-1}
        D=G[k-1][k-1]-G[k-2][k-2]
        a=rho(c[:k-2],g); z=rho(c[k:][::-1],g); u=F(c[k-2])/g; w=F(c[k-1])/g
        lhs=a+w; rhs=z+u
        assert (D>0)==(lhs<rhs) and (D==0)==(lhs==rhs); cnt+=1
print('T3 ok',cnt)
# T2: one-sided derivative of the mover's share = formula from regimes after the move
def regs_c(ys,L):
    b=F(0); c=[]; sg=[]
    for i in range(len(ys)-1):
        b+=L[i]
        c.append(2 if ys[i]<b<ys[i+1] else 0); sg.append(b)
    return c,sg
cnt=0
for _ in range(1500):
    n=random.randint(2,8); g=F(random.randint(1,300),random.randint(1,30))
    typ=random.random()
    if typ<0.3 and n%2==0: x=cand(n,g)
    else:
        x=sorted(F(random.randint(0,12),12) for _ in range(n))
    k=random.randrange(n); sgn=random.choice([1,-1])
    rest=x[:k]+x[k+1:]; y0=x[k]
    if not (0<=y0+sgn*F(1,10**9)<=1): continue
    # find piece to the right (left) of y0
    eps=F(1,10**6)
    while True:
        y1=y0+sgn*eps
        c0,c1,lo,hi=core._piece(rest,g,y1)
        if lo<=min(y0,y1) and hi>=max(y0,y1): break
        eps/=1000
    slope=c1
    ys=sorted(rest+[y1]); j=ys.index(y1); L=solve(ys,g)
    if ys.count(y1)>1: continue
    c,b=regs_c(ys,L)
    G=Gmat(c,g) if n>1 else []
    # own signs: rhs = -dphi/dy
    rhs=[F(0)]*(n-1)
    if j>=1: rhs[j-1]= F(1) if b[j-1]<y1 else F(-1)      # -sgn(b_{j-1}-y)
    if j<=n-2: rhs[j]= F(1) if b[j]>y1 else F(-1)        # sgn(b_j-y)
    beta=[sum(G[i][t]*rhs[t] for t in range(n-1)) for i in range(n-1)]
    bj=beta[j] if j<=n-2 else F(0); bjm=beta[j-1] if j>=1 else F(0)
    assert slope==bj-bjm,(x,g,k,sgn,slope,bj-bjm)
    cnt+=1
print('T2 ok',cnt)
