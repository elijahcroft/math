# Exact checks for several random walks: hitting, covering a cycle, worst starting places.
from fractions import Fraction as F
from itertools import product
import random
# ---------- walks
def solve(A,b):
    n=len(A); M=[r[:]+[b[i]] for i,r in enumerate(A)]
    for c in range(n):
        p=next(r for r in range(c,n) if M[r][c]!=0); M[c],M[p]=M[p],M[c]; iv=1/M[c][c]; M[c]=[v*iv if v else v for v in M[c]]
        for r in range(n):
            if r!=c and M[r][c]!=0:
                f=M[r][c]; M[r]=[x-f*y if y else x for x,y in zip(M[r],M[c])]
    return [M[i][n] for i in range(n)]
def hit(P,v,k):                        # expected time until one of k walks stands on v, all starts
    n=len(P); T=[t for t in product([x for x in range(n) if x!=v],repeat=k)]; ix={t:i for i,t in enumerate(T)}
    A=[[F(int(i==j)) for j in range(len(T))] for i in range(len(T))]
    for t in T:
        for u in T:
            p=F(1)
            for a,b in zip(t,u): p*=P[a][b]
            A[ix[t]][ix[u]]-=p
    x=solve(A,[F(1)]*len(T)); return {t:x[ix[t]] for t in T}
rnd=random.Random(5); bad=0; tot=0; mn=9
for _ in range(60):
    n=rnd.randint(3,5); P=[]
    for i in range(n):
        w=[F(rnd.choice((0,0,1,1,3,20))) for _ in range(n)]; w[(i+1)%n]+=1; s=sum(w); P.append([x/s for x in w])
    for k in ((2,3) if n<5 else (2,)):
        h=max(max(hit(P,v,1).values()) for v in range(n)); hk=max(max(x for t,x in hit(P,v,k).items() if len(set(t))==1) for v in range(n))
        tot+=1; bad+= hk<1/(1-(1-1/h)**k) or k*hk<h; mn=min(mn,float(k*hk/h))
print('hitting: chains tested',tot,'violations',bad,'smallest k*h^k/h',round(mn,4))
def cover(P,starts):                   # expected cover time of several walks, exact, by sets
    n=len(P); k=len(starts); full=(1<<n)-1; memo={}
    def layer(S):
        if S==full: return None
        if S in memo: return memo[S]
        pos=[t for t in product([x for x in range(n) if S>>x&1],repeat=k)]; ix={t:i for i,t in enumerate(pos)}
        A=[[F(int(i==j)) for j in range(len(pos))] for i in range(len(pos))]; b=[F(1)]*len(pos)
        for t in pos:
            for u in product(*[[y for y in range(n) if P[x][y]] for x in t]):
                p=F(1); Z=S
                for a,c in zip(t,u): p*=P[a][c]; Z|=1<<c
                if Z==S: A[ix[t]][ix[u]]-=p
                elif Z!=full: b[ix[t]]+=p*layer(Z)[u]
        x=solve(A,b); memo[S]={t:x[ix[t]] for t in pos}; return memo[S]
    S=0
    for s in starts: S|=1<<s
    return layer(S)[tuple(starts)]
def cyc(w):
    n=len(w); P=[[F(0)]*n for _ in range(n)]
    for i in range(n):
        a,b=F(w[i]),F(w[i-1]); P[i][(i+1)%n]+=a/(a+b); P[i][i-1]+=b/(a+b)
    return P
for n in (3,4,5): print('cycle',n,'one walk',cover(cyc([1]*n),(0,)),'two walks',cover(cyc([1]*n),(0,0)))
P=cyc([5,1,1,1,1]); print('weighted 5-cycle: start (0,1)',cover(P,(0,1)),'best common start',max((cover(P,(u,u)),u) for u in range(5)))
P=[[F(0)]*5 for _ in range(5)]
for i in range(5):
    nb=[j for j in (i-1,i+1) if 0<=j<5]
    for j in nb: P[i][j]=F(1,len(nb))
a,b=hit(P,0,1)[(1,)],hit(P,0,2)[(1,1)]; print('path with 4 edges, start next to the target: one walk',a,'two walks',b,'speed-up',round(float(a/b),4))
