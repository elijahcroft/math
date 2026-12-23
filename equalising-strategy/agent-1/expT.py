# Exponential infectious period (phi(k)=1/(1+k x), x = lambda * mean T; the "general stochastic epidemic").
# D_{n+1}(x) Delta_n(x) is an integer polynomial, D_m = prod_{j<m} (1+jx)^{m-j}; check coefficients >= 0.
import sys,time
from math import comb,prod
NMAX=int(sys.argv[1]); t0=time.time(); M=NMAX+1
B=prod((1+j)**(M-j) for j in range(1,M)).bit_length()+6*M+40       # a priori bound on all sums of |coefficients|
x=1<<B; L=[1+j*x for j in range(M+1)]
def pr(it):
    r=1
    for b,e in it: r*=b**e
    return r
def D(m): return pr((L[j],m-j) for j in range(1,m))
def cof(m,k): return pr((L[j],m-k) for j in range(1,k))*pr((L[j],m-j) for j in range(k+1,m))
G=[0]; Phi=[0]
for m in range(1,M+1):
    c=[None]+[cof(m,k) for k in range(1,m)]+[1]
    G.append(D(m)-sum(comb(m-1,k-1)*G[k]*c[k] for k in range(1,m)))
    Phi.append(sum(k*(k-1)*comb(m,k)*G[k]*c[k] for k in range(2,m+1)))
def signed(z,deg):
    off=sum(1<<(B*i+B-1) for i in range(deg+1)); z+=off; assert z>=0
    s=bin(z)[2:]; s='0'*((-len(s))%B)+s
    c=[int(s[i:i+B],2)-(1<<(B-1)) for i in range(len(s)-B,-1,-B)]
    return c
ok=True
for n in range(1,NMAX+1):
    a=pr((L[j],1) for j in range(1,n+1)); b=a*pr((L[j],1) for j in range(1,n))
    z=Phi[n+1]-2*Phi[n]*a+Phi[n-1]*b
    c=signed(z,n*(n+1)//2+1)
    if n<=3: print('n',n,c)
    if min(c)<0: ok=False; print('n',n,'negative at',[i for i,v in enumerate(c) if v<0][:5])
print('n <=',NMAX,'all coefficients nonnegative:',ok,'%.1fs'%(time.time()-t0))
