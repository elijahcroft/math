# exact check of each step of the proof (Fractions), separate from dl.py: works with a=log(1+H)
from fractions import Fraction as F
import math
N=12
def mul(a,b): 
    r=[F(0)]*(N+1)
    for i,x in enumerate(a):
        if x:
            for j in range(N+1-i): r[i+j]+=x*b[j]
    return r
def add(a,b): return [x+y for x,y in zip(a,b)]
def comp(f,s): # f(s), s(0)=0
    r=[F(0)]*(N+1); 
    for c in reversed(f): r=mul(r,s); r[0]+=c
    return r
cat=[F(0)]+[F(math.comb(2*n-2,n-1),n) for n in range(1,N+1)]           # B(u), Catalan
log1=[F(0)]+[F((-1)**(j+1),j) for j in range(1,N+1)]
L=comp(log1,cat); exp1=[F(0)]+[F(1,math.factorial(j)) for j in range(1,N+1)]
phi=comp(L,exp1)
print('L=log(1+B) coefficients',[str(x) for x in L[1:7]],'all>0',all(x>0 for x in L[1:]))
print('phi coefficients',[str(x) for x in phi[1:7]],'all>0',all(x>0 for x in phi[1:]))
z=[F(0)]*(N+1); z[1]=F(1); c=comp(L,z)
ge=lambda a,b: all(x>=y for x,y in zip(a,b)); sub=lambda a,b:[x-y for x,y in zip(a,b)]
K=20; M={1:c}; m={1:c}
for k in range(2,K+1): M[k]=comp(phi,add(M[k-1],c)); m[k]=comp(phi,add(m[k//2],m[k-k//2]))
for nm,A in (('caterpillar',M),('balanced',m)):
    d={k:sub(A[k+1],A[k]) for k in range(1,K)}; print(nm,'increments nondecreasing coefficientwise up to k=%d:'%K,all(ge(d[k+1],d[k]) for k in range(1,K-1)),'strict at z^2:',all(d[k+1][2]>d[k][2] for k in range(1,K-1)))
H=comp(exp1,M[5]); print('caterpillar k=5 histories',[int(x) for x in H[1:9]]); H=comp(exp1,m[5]); print('balanced k=5 histories   ',[int(x) for x in H[1:9]])
