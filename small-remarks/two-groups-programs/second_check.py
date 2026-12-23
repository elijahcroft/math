# own checks: two groups of s and n sites, birth-death process; which group is the better start for one mutant?
import random
from fractions import Fraction as F
def par(s,n,al,be): return ((1-n*al)/(s-1) if s>1 else F(0)),((1-s*be)/(n-1) if n>1 else F(0))
def U(s,n,al,be,P,Q,i,j): return (s-i)*(P*i+be*j)+(n-j)*(Q*j+al*i)
def D(s,n,al,be,P,Q,i,j): return i*(P*(s-i)+be*(n-j))+j*(Q*(n-j)+al*(s-i))
def K(s,n,al,be,i,j):
    P,Q=par(s,n,al,be); a=(s,n,al,be,P,Q); return U(*a,i,j+1)*((i+1)*n-j*s)-U(*a,i+1,j)*(i*n-(j+1)*s)
# 1. K > 0 at all corners of the parameter region, the sign slip (d<=0 at al=be), the complement symmetry
bad=cnt=slip=sym=0
for s in range(1,23):
    for n in range(1,23):
        if s==n==1: continue
        a,b=F(1,n),F(1,s)
        if s==1: C=[(a,F(0)),(a,a)]
        elif n==1: C=[(a,b),(b,b)]
        elif s<=n: C=[(F(0),F(0)),(a,F(0)),(a,a)]
        else: C=[(F(0),F(0)),(a,F(0)),(a,b),(b,b)]
        for al,be in C:
            for i in range(s):
                for j in range(n):
                    k=K(s,n,al,be,i,j); cnt+=1; bad+=k<=0
                    if al==be>0:
                        sym+= K(s,n,al,be,s-1-i,n-1-j)!=k
                        P,Q=par(s,n,al,be); slip+= k<(s+n)*U(s,n,al,be,P,Q,i,j+1)
print("corner cases",cnt,"K<=0:",bad,"| cases where 'K >= N U_B' fails:",slip,"| symmetry failures:",sym)
# 2. fixation probabilities from the process itself: exact linear equations on states (i,j)
def fix(s,n,p,q,r):
    P=p/(s-1) if s>1 else F(0); Q=q/(n-1) if n>1 else F(0); al=(1-p)/n; be=(1-q)/s
    st=[(i,j) for i in range(s+1) for j in range(n+1) if 0<i+j<s+n]; ix={x:t for t,x in enumerate(st)}; m=len(st); M=[[F(0)]*(m+1) for _ in range(m)]
    for (i,j),t in ix.items():
        rates={(i+1,j):r*(s-i)*(P*i+be*j),(i,j+1):r*(n-j)*(Q*j+al*i),(i-1,j):i*(P*(s-i)+be*(n-j)),(i,j-1):j*(Q*(n-j)+al*(s-i))}
        for y,w in rates.items():
            if w==0: continue
            M[t][t]+=w
            if y in ix: M[t][ix[y]]-=w
            elif y==(s,n): M[t][m]+=w
    for c in range(m):
        k=next(k for k in range(c,m) if M[k][c]!=0); M[c],M[k]=M[k],M[c]; v=M[c][c]; M[c]=[x/v for x in M[c]]
        for k in range(m):
            if k!=c and M[k][c]!=0: w=M[k][c]; M[k]=[x-w*y for x,y in zip(M[k],M[c])]
    f={x:M[t][m] for x,t in ix.items()}; f[(0,0)]=F(0); f[(s,n)]=F(1); return f
sg=lambda x:(x>0)-(x<0); rnd=random.Random(7); sets=pairs=wrong=eq=0
import time; t0=time.time()
while time.time()-t0<60:
    s,n=rnd.randint(1,5),rnd.randint(1,5)
    if s==n==1: continue
    q=F(rnd.randint(0,19),20) if n>1 else F(0); p=F(rnd.randint(0,19),20) if s>1 else F(0)
    if s>1 and rnd.random()<.15:
        p=1-n*(1-q)/s
        if not 0<=p<1: continue
    r=rnd.choice([F(1,50),F(1,3),F(9,10),F(1),F(11,10),F(2),F(30)]); f=fix(s,n,p,q,r); w=sg(s*(1-p)-n*(1-q)); sets+=1; eq+=w==0
    for i in range(s):
        for j in range(n): pairs+=1; wrong+= sg(f[i+1,j]-f[i,j+1])!=w
print("parameter sets",sets,"(balanced:",eq,") pairs",pairs,"wrong signs:",wrong)
# 3. sum (1-T_v) x_v >= 0 on random weighted directed graphs, r>=1 (and a look at r<1)
def fixset(N,W,r):
    m=2**N-2; M=[[F(0)]*(m+1) for _ in range(m)]
    for S in range(1,2**N-1):
        for x in range(N):
            for y in range(N):
                if W[x][y]==0 or (S>>x&1)==(S>>y&1): continue
                w=W[x][y]*(r if S>>x&1 else 1); T=S|1<<y if S>>x&1 else S&~(1<<y); M[S-1][S-1]+=w
                if T==2**N-1: M[S-1][m]+=w
                elif T: M[S-1][T-1]-=w
    for c in range(m):
        k=next(k for k in range(c,m) if M[k][c]!=0); M[c],M[k]=M[k],M[c]; v=M[c][c]; M[c]=[x/v for x in M[c]]
        for k in range(m):
            if k!=c and M[k][c]!=0: w=M[k][c]; M[k]=[x-w*y for x,y in zip(M[k],M[c])]
    return [M[(1<<v)-1][m] for v in range(N)]
res={}; t0=time.time()
while time.time()-t0<40:
    N=rnd.choice([3,3,4]); W=[]
    for x in range(N):
        row=[rnd.choice([0,0,1,2,5,40]) if y!=x else rnd.choice([0,0,3]) for y in range(N)]; row[(x+1)%N]+=1; W.append([F(a,sum(row)) for a in row])
    r=rnd.choice([F(1,20),F(1,2),F(1),F(3,2),F(5),F(100)]); x=fixset(N,W,r); v=sum((1-sum(W[u][k] for u in range(N)))*x[k] for k in range(N)); a=res.setdefault(r,[0,0]); a[0]+=1; a[1]+=v<0
print("colder-is-better sums, r: [graphs, negative]",{str(k):v for k,v in sorted(res.items())})
