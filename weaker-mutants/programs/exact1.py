# program 1: exact fixation probabilities by Gaussian elimination over all mutant sets, Fractions
from fractions import Fraction as Fr
def fix(W,r):
    n=len(W); N=1<<n; m=N-2
    A=[[Fr(0)]*(m+1) for _ in range(m)]
    for S in range(1,N-1):
        i=S-1; tot=Fr(0)
        for y in range(n):
            if S>>y&1: c=sum((W[x][y] for x in range(n) if not S>>x&1),Fr(0)); S2=S&~(1<<y)
            else: c=r*sum((W[x][y] for x in range(n) if S>>x&1),Fr(0)); S2=S|1<<y
            tot+=c
            if S2==N-1: A[i][m]+=c
            elif S2: A[i][S2-1]-=c
        A[i][i]+=tot
    for k in range(m):
        p=next(i for i in range(k,m) if A[i][k]!=0); A[k],A[p]=A[p],A[k]
        q=1/A[k][k]; A[k]=[a*q for a in A[k]]
        for i in range(m):
            if i!=k and A[i][k]!=0:
                f=A[i][k]; A[i]=[a-f*b for a,b in zip(A[i],A[k])]
    return [A[(1<<v)-1][m] for v in range(n)]
def test(W,r):
    n=len(W); assert all(sum(row)==1 and min(row)>=0 for row in W)
    x=fix(W,r); T=[sum(W[u][v] for u in range(n)) for v in range(n)]
    return sum((1-T[v])*x[v] for v in range(n)),x,T
def G4(be,ga):  # 0,1 = a,a' ; 2 = b ; 3 = c
    o,z=Fr(1),Fr(0)
    return [[z,z,o,z],[z,z,o,z],[z,z,1-be,be],[ga,ga,z,1-2*ga]]
if __name__=="__main__":
    for r in (Fr(1,10**4),Fr(1,1000),Fr(1,300),Fr(1,100),Fr(1,30)):
        best=None
        for be in (Fr(1,3),Fr(1,10),Fr(1,30),Fr(1,100),Fr(1,300),Fr(1,1000),Fr(1,10**4)):
            for q in (Fr(1,8),Fr(1,5),Fr(1,3),Fr(2,5),Fr(9,20)):
                s,x,T=test(G4(be,be*q),r); v=s/(sum(abs(1-t)*y for t,y in zip(T,x)))
                if best is None or v<best[0]: best=(v,be,q)
        print(r,float(best[0]),best[1],best[2])
