from ser import *
import sys
K=int(sys.argv[1]); B=K*K//2+6*K+80
Y,e,g,c,T=setup(K,B); u=[e[k]-1 for k in range(K+1)]
V=[u[k]*T[k] for k in range(K+1)]; X=[u[k]**2*T[k] for k in range(K+1)]
P=add(one(K),V); H=add(sc(2,mul(V,mul(P,P))),sc(-1,mul(add(T,V),mul(X,X))))
minratio(H,B,'2W/T0 for k<=%d'%K)
W2=mul(T,H); D=mul(g,W2)   # should equal n(n+1) Delta_n (1+y)^C(n+1,2) at index n+1
A=mul(g,th(T))              # a_n (1+y)^C(n,2)
ok=True
for n in range(1,K):
    E2=lambda m:(1+Y)**((n+1)*n//2-m*(m-1)//2)
    ok&= D[n+1]==n*(n+1)*(A[n+1]*E2(n+1)-2*A[n]*E2(n)+A[n-1]*E2(n-1))
print('generating-function identity for Delta_n, n<%d:'%K,ok)
