# Exact test of  h^k_max >= 1/(1-(1-1/h_max)^k) >= h_max/k  (sharp form of Efremenko-Reingold Open Problem 3.4)
from fractions import Fraction as Fr
import itertools, random
def solve(A,b):
    n=len(A);M=[r[:]+[x] for r,x in zip(A,b)]
    for c in range(n):
        p=next(r for r in range(c,n) if M[r][c]!=0);M[c],M[p]=M[p],M[c]
        iv=1/M[c][c];M[c]=[x*iv for x in M[c]]
        for r in range(n):
            if r!=c and M[r][c]!=0:
                f=M[r][c];M[r]=[x-f*y for x,y in zip(M[r],M[c])]
    return [r[-1] for r in M]
def hk(P,v,k):
    """expected time until one of k independent walks is at v; dict start tuple -> value"""
    n=len(P);S=list(itertools.product([i for i in range(n) if i!=v],repeat=k));ix={s:i for i,s in enumerate(S)}
    A=[[Fr(int(i==j)) for j in range(len(S))] for i in range(len(S))]
    for s in S:
        for t in S:
            p=Fr(1)
            for a,b in zip(s,t):p*=P[a][b]
            A[ix[s]][ix[t]]-=p
    x=solve(A,[Fr(1)]*len(S));return {s:x[ix[s]] for s in S}
def check(P,k):
    n=len(P);h1=max(max(hk(P,v,1).values()) for v in range(n));Hk=max(max(hk(P,v,k).values()) for v in range(n))
    sharp=1/(1-(1-1/h1)**k);return h1,Hk,sharp
random.seed(5);worst=None;cnt=0;eq=0
def rec(name,P,k):
    global worst,cnt,eq
    h1,Hk,sh=check(P,k);cnt+=1
    assert Hk>=sh>=h1/k,(name,h1,Hk,sh)
    if Hk==sh:eq+=1
    s=h1/Hk/k
    if worst is None or s>worst[0]:worst=(s,name,k,h1,Hk)
for n in (3,4):
  E=list(itertools.combinations(range(n),2))
  for m in range(1<<len(E)):
    A=[[0]*n for _ in range(n)]
    for b,(i,j) in enumerate(E):
        if m>>b&1:A[i][j]=A[j][i]=1
    R=[row[:] for row in A]
    for _ in range(n):R=[[int(any(R[i][l] and (A[l][j] or l==j) for l in range(n))) for j in range(n)] for i in range(n)]
    if not all(all(r) for r in R) :continue
    P=[[Fr(x,sum(r)) for x in r] for r in A]
    for k in (2,3):rec(("graph",n,m),P,k)
print("simple graphs ok",cnt,"equality cases",eq,"largest speedup/k",worst[1:],float(worst[0]))
worst=None;c0=cnt
for t in range(250):   # directed weighted chains, very uneven
    n=random.choice((2,3,4));P=[]
    for i in range(n):
        w=[random.choice((0,1,1,5,100,1000)) for _ in range(n)];w[(i+1)%n]+=1
        P.append([Fr(x,sum(w)) for x in w])
    for k in ((2,3) if n<4 else (2,)):rec(("chain",t),P,k)
print("directed chains ok",cnt-c0,"largest speedup/k",float(worst[0]))
for n in (3,4,5):
    P=[[Fr(int(i!=j),n-1) for j in range(n)] for i in range(n)];print("K",n,[str(x) for x in check(P,2)])
# specific (not farthest) start: speed-up can exceed k. Path 0-1-...-m, start 1, target 0
for m in (4,5,6,7,8):
    n=m+1;P=[[Fr(0)]*n for _ in range(n)]
    for i in range(n):
        nb=[j for j in (i-1,i+1) if 0<=j<n]
        for j in nb:P[i][j]=Fr(1,len(nb))
    a=hk(P,0,1)[(1,)];b=hk(P,0,2)[(1,1)];print("path with",m,"edges, start next to target: h=",a,"h2=",b,"speed-up",float(a/b))
