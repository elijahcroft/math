# exact test of every step of Lemma G and of the linear-payoff conclusion. m=1..5, random fractions incl. lopsided ones
from fractions import Fraction as F
import random,sys
from tw11 import solve,system
def run(m,lam,q,th,p,s,linear):
    e=1-q;r0=1/(1-e+e*p);r=1+(r0-1)*s;a=lam*p*r
    L=[None]+[lam]*(m-1)+[a,F(0)];Q=[None]+[q]*m+[r*q]
    A,g,I=system(m,lam,q,th,p,r);n=len(g)
    if linear: rhs=[F(-1)]*n   # phi=-W (theta=0): A(-W)=-1
    else: rhs=g
    f=solve(A,rhs);d=[None]+[f[I[i,m]]-f[I[i,m+1]] for i in range(1,m+1)]
    assert min(d[1:])>0
    # derivative in r, exactly: phi'=-A^{-1}A' phi, A' from two values of r (A is linear in r)
    A2,_,_=system(m,lam,q,th,p,r+1);dA=[[A2[i][j]-A[i][j] for j in range(n)] for i in range(n)]
    X=solve(A,[-sum(dA[i][j]*f[j] for j in range(n) if dA[i][j]) for i in range(n)])
    pi=[F(1)]
    for k in range(1,m+2): pi.append(pi[-1]*(lam*p*r/(q*r) if k==m+1 else lam/q))
    t=sum(pi);pi=[x/t for x in pi]
    S=sum(pi[k-1]*X[I[k,k]] for k in range(1,m+1));Xt=X[I[m+1,m+1]]
    # h
    B=[[F(0)]*n for _ in range(n)];b=[F(0)]*n
    for (i,j),k in I.items():
        B[k][k]+=1+th+L[j]
        if j<=m and L[j]: B[k][I[i+1,j+1]]-=L[j]
        if j>i: B[k][I[i,j-1]]-=Q[j];B[k][I[i+1,j]]-=1-Q[j]
        else: B[k][I[1,i]]-=e;b[k]+=q if i==m+1 else 0
        b[k]+=th
    hh=solve(B,b);h=lambda i,j:hh[I[i,j]]
    assert all(0<=x<=1 for x in hh)
    D={(i,j):h(i+1,j+1)-h(i,j) for j in range(1,m+1) for i in range(1,j+1)}
    ga=[None]+[h(1,j+1)-h(1,j) for j in range(1,m+1)]
    # row-1 formula for gamma_j
    for j in range(1,m+1):
        z=(1-Q[j+1])*D[1,j]+(L[j+1]*D[1,j+1] if j+1<=m else 0)+th*(1-h(1,j))
        assert ga[j]*(1+th)==z,('gamma',m,j)
    sig=lambda i:q if i==m+1 else F(0)
    # function f of j
    fj=[None]*(m+1);fj[m]=F(1)
    if m>=2: fj[m-1]=(a+r*q)/q
    for j in range(m-1,1,-1): fj[j-1]=((q+lam)*fj[j]-L[j+1]*fj[j+1])/q
    assert all(fj[j]>=fj[j+1] for j in range(1,m)) and fj[m]>0
    strict=0
    for (i,j),val in D.items():
        # equation and row sums
        if i<j<m: rhs_=q*D[i,j-1]+e*D[i+1,j]+L[j+1]*D[i+1,j+1];row=q*fj[j-1]+e*fj[j]+L[j+1]*fj[j+1]
        elif i<j: rhs_=q*D[i,m-1]+(1-r*q)*D[i+1,m];row=q*fj[m-1]+(1-r*q)*fj[m]
        else:
            rhs_=(L[i+1]*D[i+1,i+1] if i<m else 0)+e*ga[i]+sig(i+1)-sig(i)
            c1=e*(1-Q[i+1])/(1+th);c2=e*L[i+1]/(1+th) if i<m else F(0)
            row=(L[i+1]*fj[i+1] if i<m else 0)+c1*fj[i]+(c2*fj[i+1] if i<m else 0)
        assert (1+th+L[j])*val==rhs_,('eq',i,j,m)
        gap=(1+th+L[j])*fj[j]-row
        assert gap>=0,('superharmonic',i,j,m,float(gap))
        if i==j: assert gap>0,('strict',i,m)
        assert val>=0
    assert D[m,m]>0
    # link e_i(start weights) = -(const) Delta_i(m)
    assert S<0
    if linear: assert S+pi[m]*p*Xt==0 and Xt>0
    return S,Xt
if __name__=="__main__":
    random.seed(int(sys.argv[1]));N=int(sys.argv[2])
    rf=lambda lo,hi:F(max(1,round(10**random.uniform(lo,hi)*10**4)),10**4)
    for linear in(True,False):
      for m in(1,2,3,4,5):
        k=N if m<4 else N//5
        for _ in range(k):
            lam=rf(-2,3);u=rf(-3,2.5);q=1/(1+u);p=1/(1+rf(-3,3));th=F(0) if linear else rf(-3,1)
            run(m,lam,q,th,p,random.choice([F(0),F(1),F(random.randint(1,99),100)]),linear)
        print('linear' if linear else 'discounted','m',m,k,'cases, all steps exact: ok',flush=True)
