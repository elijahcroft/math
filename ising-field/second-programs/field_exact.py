# Kargin's (2011) wording: connected graph, couplings >=0, arbitrary real external field. Heat-bath Glauber.
# Exact eigenvalue counts by rational LDL^T (Sylvester inertia): number of eigenvalues of L=sum_x(I-K_x) below c.
from fractions import Fraction as Fr
import itertools
def count_below(n,Jw,Hw,c):
    """Jw[(i,j)]=exp(2J_ij), Hw[i]=exp(2H_i) rational. returns #eigenvalues of L below c"""
    S=list(itertools.product((1,-1),repeat=n));ix={s:i for i,s in enumerate(S)}
    def w(s):   # weight up to constant: product over agreeing edges and plus spins
        p=Fr(1)
        for (i,j),x in Jw.items():
            if s[i]==s[j]:p*=x
        for i in range(n):
            if s[i]==1:p*=Hw[i]
        return p
    N=len(S);A=[[Fr(0)]*N for _ in range(N)]
    for s in S:
        a=ix[s];A[a][a]-=c*w(s)
        for i in range(n):
            t=s[:i]+(-s[i],)+s[i+1:];r=w(t)/(w(s)+w(t));A[a][a]+=w(s)*r;A[a][ix[t]]-=w(s)*r
    assert all(A[i][j]==A[j][i] for i in range(N) for j in range(N))
    neg=0
    for k in range(N):
        d=A[k][k];assert d!=0;neg+=d<0
        for i in range(k+1,N):
            if A[i][k]!=0:
                f=A[i][k]/d
                for j in range(k,N):A[i][j]-=f*A[k][j]
    return neg
def bracket(n,Jw,Hw):
    lo,hi=Fr(0),Fr(1)
    for _ in range(30):
        m=(lo+hi)/2+Fr(1,10**12+39)
        if count_below(n,Jw,Hw,m)>=2:hi=m
        else:lo=m
    return float(lo),float(hi)
A=Fr(100);D=Fr(20)
for B in (Fr(1),Fr(2),Fr(4),Fr(10),Fr(20)):
    print("exp2J01=100 exp2H=20 exp2J12=",B,"gap in",bracket(3,{(0,1):A,(1,2):B},[D]*3))
