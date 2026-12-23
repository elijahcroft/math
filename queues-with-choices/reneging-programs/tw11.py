# exact: X_top, e_i(top), Delta(top) in the family r, extreme regimes
from fractions import Fraction as F
import random,sys
def solve(A,b):
    n=len(A);M=[r[:]+[x] for r,x in zip(A,b)]
    for c in range(n):
        pv=next(r for r in range(c,n) if M[r][c]!=0)
        M[c],M[pv]=M[pv],M[c]; iv=1/M[c][c]; M[c]=[x*iv for x in M[c]]
        for r in range(n):
            if r!=c and M[r][c]!=0:
                t=M[r][c]; M[r]=[x-t*y if y else x for x,y in zip(M[r],M[c])]
    return [M[i][n] for i in range(n)]
def system(m,lam,q,th,p,r):
    S=[(i,j) for j in range(1,m+2) for i in range(1,j+1)];I={s:k for k,s in enumerate(S)};n=len(S)
    A=[[F(0)]*n for _ in S];g=[F(0)]*n
    for (i,j),k in I.items():
        A[k][k]+=1+th
        if j<m: A[k][k]+=lam;A[k][I[i,j+1]]-=lam
        elif j==m: A[k][k]+=lam*p*r;A[k][I[i,j+1]]-=lam*p*r
        if i==1: A[k][I[j,j]]-=1-q;g[k]=q
        else:
            l=q*r if j==m+1 else q
            A[k][I[i-1,j-1]]-=l;A[k][I[i-1,j]]-=1-l
    return A,g,I
def test(m,lam,q,th,p,s):
    e=1-q;r0=1/(1-e+e*p);r=1+(r0-1)*s
    A,g,I=system(m,lam,q,th,p,r);f=solve(A,g)
    n=len(f);AT=[[A[c][r_] for c in range(n)] for r_ in range(n)]
    st=[F(0)]*n;st[I[m+1,m+1]]=F(1);O=solve(AT,st)
    d=[f[I[i,m]]-f[I[i,m+1]] for i in range(1,m+1)]
    es=[q*O[I[i+1,m+1]]-lam*p*O[I[i,m]] for i in range(1,m+1)]
    return sum(x*y for x,y in zip(d,es)),es,d
if __name__=="__main__":
    random.seed(int(sys.argv[1])); N=int(sys.argv[2])
    rf=lambda lo,hi:F(round(10**random.uniform(lo,hi)*10**6),10**6)
    for m in(1,2,3,4):
        neg=0;ne=0;w=None
        for _ in range(N if m<4 else N//4):
            lam=rf(0,6);a=rf(-4,1);p=min(a/lam,F(999,1000));u=rf(-2,2);q=1/(1+u);th=rf(-3,1)
            X,es,d=test(m,lam,q,th,p,random.choice([F(0),F(1,2),F(1)]))
            assert min(d)>0
            if min(es)<0: ne+=1
            if X<0: neg+=1;w=(m,float(lam),float(a),float(q),float(th),float(X))
        print(m,'X_top<0:',neg,'some e_i<0:',ne,w,flush=True)
