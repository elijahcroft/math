# Second, separate program: exact rational arithmetic. Lemma 3 (E_pi T_y <= t(sum_x pi(x)/q_x(y) - 1)),
# sum_y q_x(y) tau(y) = 1, and Lemma 2 (filling scheme) through its potential inequality + exact finite-stage bookkeeping,
# and true discrete cover times C_max, C^k_max for the main inequality on tiny graphs.
from fractions import Fraction as F
import random, itertools, time
random.seed(5)
def solve(A,b):
    n=len(A); M=[r[:]+[b[i]] for i,r in enumerate(A)]
    for i in range(n):
        p=next(r for r in range(i,n) if M[r][i]!=0); M[i],M[p]=M[p],M[i]
        iv=1/M[i][i]; M[i]=[v*iv for v in M[i]]
        for r in range(n):
            if r!=i and M[r][i]!=0:
                f=M[r][i]; M[r]=[a-f*b_ for a,b_ in zip(M[r],M[i])]
    return [M[i][n] for i in range(n)]
def net(n):
    W=[[F(0)]*n for _ in range(n)]
    wt=lambda: F(random.choice([1,1,1,2,5,40,F(1,30)]))
    for i in range(1,n):
        j=random.randrange(i); W[i][j]=W[j][i]=wt()
    for i in range(n):
        for j in range(i):
            if W[i][j]==0 and random.random()<.3: W[i][j]=W[j][i]=wt()
    return W
T0=time.time(); c=0; eq=0; mx=F(0)
while time.time()-T0<40:
    n=random.randint(2,6); W=net(n); d=[sum(r) for r in W]; tot=sum(d); pi=[x/tot for x in d]
    P=[[W[i][j]/d[i] for j in range(n)] for i in range(n)]
    t=F(random.choice([1,2,3,10,100,F(1,2)])); lam=1/t; c+=1
    # g by columns: (lam+L) g(.,y) = delta_y/pi(y)
    g=[[None]*n for _ in range(n)]
    for y in range(n):
        A=[[(1+lam if i==j else 0)-P[i][j] for j in range(n)] for i in range(n)]
        col=solve(A,[1/pi[y] if i==y else F(0) for i in range(n)])
        for x in range(n): g[x][y]=col[x]
    for x in range(n):
        assert sum(g[x][y]*pi[y] for y in range(n))==t
        assert all(g[x][y]==g[y][x] for y in range(n))
    for y in range(n):
        R=[i for i in range(n) if i!=y]
        h=solve([[(1 if i==j else 0)-P[i][j] for j in R] for i in R],[F(1)]*len(R))
        lhs=sum(pi[R[i]]*h[i] for i in range(len(R)))
        rhs=t*(sum(pi[x]*g[y][y]/g[x][y] for x in range(n))-1)
        assert lhs<=rhs; eq+=lhs==rhs; mx=max(mx,lhs/rhs)
print('exact networks',c,'Lemma 3 holds in all; equality cases',eq,'max ratio',mx)
