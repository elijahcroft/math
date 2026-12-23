# exact series in z with coefficients in Z[y] (Kronecker packed), constant infectious period.
# A series A is a list a[0..K], a[k] = k! * [z^k]A, evaluated at y = 2^B (signed digits = coefficients of y^j)
from math import comb, factorial
def setup(K,B):
    Y=1<<B; e=[1]
    for k in range(4*K+5): e.append(e[-1]*(1+Y))
    # conn[k] = sum over connected graphs of y^edges
    g=[ (1+Y)**(k*(k-1)//2) for k in range(K+1)]
    c=[0]*(K+1)
    for k in range(1,K+1):
        c[k]=g[k]-sum(comb(k-1,j-1)*c[j]*g[k-j] for j in range(1,k))
    T=[k*c[k] for k in range(K+1)]
    return Y,e,g,c,T
def mul(A,Bs):
    K=len(A)-1
    return [sum(comb(k,j)*A[j]*Bs[k-j] for j in range(k+1) if A[j] and Bs[k-j]) for k in range(K+1)]
def add(*L): return [sum(x) for x in zip(*L)]
def sc(c,A): return [c*x for x in A]
def th(A): return [k*x for k,x in enumerate(A)]
def one(K): return [1]+[0]*K
def unpack(v,B):
    out=[]; M=1<<B; H=M>>1
    s=1
    if v<0: s=-1; v=-v
    while v:
        d=v&(M-1); v>>=B
        if d>=H: d-=M; v+=1
        out.append(s*d)
    return out
def minratio(A,B,name):
    bad=[]
    for k,v in enumerate(A):
        if v:
            c=unpack(v,B); m=min(c)
            if m<0: bad.append((k,[j for j,x in enumerate(c) if x<0][:6]))
    print(name,'OK' if not bad else 'NEG at (k,[powers])',bad[:6],flush=True)
    return not bad
