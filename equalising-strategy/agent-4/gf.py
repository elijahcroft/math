# EGF identities for constant T (G(N,p)), exact Fractions. y = p/(1-p), w = 1+y.
from fractions import Fraction as Fr
from math import comb, factorial
import sys
def series(y, M):
    w = 1 + y
    C = [Fr(0)]*(M+1)
    for N in range(1, M+1):
        C[N] = w**comb(N,2) - sum(comb(N-1,k-1)*C[k]*w**comb(N-k,2) for k in range(1,N))
    return w, C
def mul(a,b,M):
    # EGF product, coefficient arrays of z^k/k!
    r=[Fr(0)]*(M+1)
    for i,x in enumerate(a):
        if x==0: continue
        for j in range(0,M+1-i):
            if b[j]!=0: r[i+j]+=comb(i+j,i)*x*b[j]
    return r
def run(y, M):
    w,C = series(y,M)
    F  = [w**comb(k,2) for k in range(M+1)]
    Fw = [F[k]*w**k for k in range(M+1)]
    l  = [k*C[k] for k in range(M+1)]
    lw = [l[k]*w**k for k in range(M+1)]
    d  = [l[k]*(w**k-1) for k in range(M+1)]
    D2 = [l[k]*(w**k-1)**2 for k in range(M+1)]
    one=[Fr(1)]+[Fr(0)]*M
    opd=[one[k]+d[k] for k in range(M+1)]
    pos = [2*x for x in mul(d, mul(opd,opd,M), M)]
    neg = mul(lw, mul(D2,D2,M), M)
    S = [pos[k]-neg[k] for k in range(M+1)]
    T = mul(l,S,M)
    FS = mul(Fw,S,M)
    # direct a_N
    a=[Fr(0)]*(M+2)
    for N in range(1,M+2):
        if N<=M: a[N]=sum(k*k*comb(N,k)*C[k]*w**comb(N-k,2) for k in range(1,N+1))/w**comb(N,2)
    return w,C,S,T,FS,a,pos,neg
if __name__=="__main__":
    M=int(sys.argv[1]) if len(sys.argv)>1 else 14
    for y in [Fr(1,20),Fr(1,10),Fr(1,5),Fr(1,2),Fr(1),Fr(3)]:
        w,C,S,T,FS,a,pos,neg = run(y,M)
        ok=True
        for n in range(1,M-1):
            Delta = a[n+1]-2*a[n]+a[n-1]
            # (n+1)! [z^{n+1}] z Fw S = (n+1) * FS[n]  (EGF coefficient arrays)
            lhs = n*(n+1)*Delta*w**comb(n+1,2)
            rhs = (n+1)*FS[n]
            if lhs!=rhs: ok=False; print("MISMATCH",y,n,float(lhs),float(rhs))
        print("y",y,"identity ok",ok,"minS/pos",min(float(S[k]/pos[k]) for k in range(1,M+1)),
              [round(float(S[k]/pos[k]),3) for k in range(1,M+1)], "T>=0", all(t>=0 for t in T))
