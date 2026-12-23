# Exact check: for u ~ pi, two walks from the same u cover at time ceil(tau/2) in law, tau = cover time of ONE walk from u ~ pi (discrete time)
from fractions import Fraction as Fr
import itertools, random
from op61_exact_lib import cover2
from hit_exact_lib import solve
def single(W):
    """returns lists E_u[tau], E_u[ceil(tau/2)] exactly.  Uses states (vertex,visited,parity)"""
    n=len(W);P=[[Fr(x,sum(r)) for x in r] for r in W];full=(1<<n)-1
    val={}  # val[m,v,par] = (expected remaining steps, prob that remaining number of steps is odd)
    for m in sorted(range(1,full+1),key=lambda m:-bin(m).count('1')):
        V=[i for i in range(n) if m>>i&1]
        if m==full:
            for v in V:val[m,v]=(Fr(0),Fr(0));
            continue
        N=len(V);ix={v:i for i,v in enumerate(V)}
        A=[[Fr(int(i==j)) for j in range(N)] for i in range(N)];B=[r[:] for r in A];b=[Fr(1)]*N;c=[Fr(1)]*N  # odd(v)=sum p*(1-odd(next))
        for v in V:
            for x in range(n):
                p=P[v][x]
                if not p:continue
                m2=m|1<<x
                if m2==m:A[ix[v]][ix[x]]-=p;B[ix[v]][ix[x]]+=p
                else:b[ix[v]]+=p*val[m2,x][0];c[ix[v]]-=p*val[m2,x][1]
        e=solve(A,b);o=solve(B,c)
        for v in V:val[m,v]=(e[ix[v]],o[ix[v]])
    E=[val[1<<u,u][0] for u in range(n)];O=[val[1<<u,u][1] for u in range(n)]
    return E,[(e+o)/2 for e,o in zip(E,O)]
def cyc(n):
    W=[[0]*n for _ in range(n)]
    for i in range(n):W[i][(i+1)%n]=W[(i+1)%n][i]=1
    return W
for n in (3,4,5,6):
    W=cyc(n);C=cover2(W);E,H=single(W);assert all(C[u,u]==H[u] for u in range(n));print("cycle",n,"one walk",E[0],"two walks",C[0,0],"speed-up",float(E[0]/C[0,0]))
random.seed(3)
for t in range(25):
    n=random.choice((3,4,5));W=[[0]*n for _ in range(n)]
    for i in range(1,n):
        j=random.randrange(i);W[i][j]=W[j][i]=random.randint(1,9)
    for i in range(n):
        for j in range(i+1):
            if random.random()<.4:W[i][j]=W[j][i]=random.randint(1,30)
    C=cover2(W);E,H=single(W);d=[sum(r) for r in W]
    assert sum(d[u]*C[u,u] for u in range(n))==sum(d[u]*H[u] for u in range(n))
print("weighted graphs: pi-average identity holds exactly in 25 random cases")
