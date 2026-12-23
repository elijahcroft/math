# Exact check of Conjectures 6.2 and 6.3 of Voorhees-Ryder (Fractions; full N x N matrix, no lumping)
from fractions import Fraction as F
import itertools, math
def W(s,n,p,q):
    N=s+n
    M=[[F(0)]*N for _ in range(N)]
    for i in range(N):
        for j in range(N):
            if i==j: continue
            if i<s and j<s: M[i][j]=p/(s-1)
            elif i<s: M[i][j]=(1-p)/n
            elif j<s: M[i][j]=(1-q)/s
            else: M[i][j]=q/(n-1)
    assert all(sum(r)==1 for r in M)
    return M
def solve(A,b):
    n=len(A); A=[r[:]+[x] for r,x in zip(A,b)]
    for c in range(n):
        k=next(i for i in range(c,n) if A[i][c]!=0)
        A[c],A[k]=A[k],A[c]
        iv=1/A[c][c]; A[c]=[x*iv for x in A[c]]
        for i in range(n):
            if i!=c and A[i][c]!=0:
                f=A[i][c]; A[i]=[x-f*y for x,y in zip(A[i],A[c])]
    return [r[-1] for r in A]
def hit(M,t):
    N=len(M); idx=[i for i in range(N) if i!=t]
    A=[[(1 if i==j else 0)-M[i][j] for j in idx] for i in idx]
    x=solve(A,[F(1)]*(N-1)); return dict(zip(idx,x))
bad=dict(ss=0,nn=0,sn_printed=0,ns_printed=0,sn_corr=0,ns_corr=0); tot=0; eqprinted=0
vals=[F(0),F(1,7),F(2,5),F(1,2),F(5,6)]
first=None
for s in range(2,6):
  for n in range(2,6):
    for p in vals:
      for q in vals:
        M=W(s,n,p,q); tot+=1
        hN=hit(M,s); hS=hit(M,0)       # targets: first vertex of V_n, first of V_s
        ss=hS[1]; nn=hN[s+1]; sn=hN[0]; ns=hS[s]
        assert all(hN[i]==sn for i in range(s)) and all(hS[i]==ns for i in range(s,s+n))
        bad['ss']+= ss!=s*(s-1)*(2-p-q)/((1-q)*(s-1+p))
        bad['nn']+= nn!=n*(n-1)*(2-p-q)/((1-p)*(n-1+q))
        A=(n-1)*(2*n-1)-(n-1)**2*p-n*(n-2)*q; B=(s-1)*(2*s-1)-(s-1)**2*q-s*(s-2)*p
        pr=A/((1-p)*(s-1+q)); pr2=B/((1-q)*(n-1+p))
        bad['sn_printed']+= sn!=pr; bad['ns_printed']+= ns!=pr2
        if (sn==pr) != (s==n): print('unexpected equality',s,n,p,q)
        bad['sn_corr']+= sn!=A/((1-p)*(n-1+q)); bad['ns_corr']+= ns!=B/((1-q)*(s-1+p))
        if s!=n and first is None: first=(s,n,p,q,'true h(s,n)',sn,'printed',pr,'true h(n,s)',ns,'printed',pr2)
print('cases',tot,'mismatches',bad); print('first with s!=n',first)
