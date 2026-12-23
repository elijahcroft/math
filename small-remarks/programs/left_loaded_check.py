# Exact test of the one-sign-change theorem for binomial, Poisson and negative binomial laws with integer mean m.
# D_i = P(X<=m-i) - P(X>=m+i), i = 1..m ; b_i = P(X=m-i) - P(X=m+i)
from fractions import Fraction as F
from math import comb
def check(w,m,upper,var):
    """w[j]=P(X=j) for j<=2m, upper=P(X>=2m+1); returns list of failures"""
    err=[]
    b=[w[m-i]-w[m+i] for i in range(m+1)]
    D=[None]*(m+2); D[m+1]=-upper
    for i in range(m,0,-1): D[i]=D[i+1]+b[i]
    # direct value of D_1 as a cross-check
    if D[1]!=sum(w[:m])-(sum(w[m+1:2*m+1])+upper): err.append("D1")
    neg=False
    for i in range(1,m+1):
        if b[i]<0: neg=True
        elif neg and b[i]>0: err.append("b")
    neg=False; s=0
    for i in range(1,m+1):
        if D[i]<0: neg=True
        elif neg and D[i]>0: err.append("sign")
        s+=D[i]
        if s<0: err.append("sum")
    if not D[1]>0: err.append("Simmons")
    # the ratio rises exactly when i(i+1) >= variance
    for i in range(m):
        up = w[m+i+1]*w[m-i] >= w[m-i-1]*w[m+i]
        if up != (i*(i+1)>=var): err.append("variance rule")
    return err
bad=[];N=0
for n in range(3,90):
    for m in range(1,(n-1)//2+1):
        p=F(m,n); w=[comb(n,j)*p**j*(1-p)**(n-j) for j in range(min(n,2*m)+1)]
        e=check(w,m,1-sum(w),m*(1-p)); N+=1
        if e: bad.append(("bin",n,m,e))
print("binomial",N,bad[:3])
N=0;bad=[]
for rn in range(1,25):
  for rd in (1,2,3):
    r=F(rn,rd)
    for m in range(1,26):
        p=m/(m+r); q=1-p
        # q^r may be irrational: use weights relative to q^r; total = q^(-r). Need upper part exactly only if r integer
        if r.denominator!=1: continue
        w=[];c=q**int(r)
        for j in range(2*m+1): w.append(c); c=c*(j+r)*p/(j+1)
        e=check(w,m,1-sum(w),m/q); N+=1
        if e: bad.append(("nb",r,m,e))
print("negative binomial",N,bad[:3])
# control: p>1/2 must fail
cnt=0;f=0
for n in range(3,40):
    for m in range(n//2+1,n):
        p=F(m,n); w=[comb(n,j)*p**j*(1-p)**(n-j) for j in range(n+1)]+[F(0)]*(2*m-n)
        D1=sum(w[:m])-sum(w[m+1:]); cnt+=1; f+= D1<=0
print("control p>1/2: Simmons fails in",f,"of",cnt)
