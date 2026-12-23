# Section 5: is P(Bin(k,q)=ceil(kq)) >= c/sqrt(kq) uniformly for kq>=1, q<=1/2 ?  and the exact light-pivot limit of the construction
from math import lgamma, log, exp, ceil, sqrt
def pm(k,q,j): return exp(lgamma(k+1)-lgamma(j+1)-lgamma(k-j+1)+j*log(q)+(k-j)*log(1-q)) if 0<q<1 else float(j==k*q)
worst=(9,)
for k in list(range(2,400))+[1000,5000,20000,100000]:
    for i in range(1,2001):
        q=0.5*i/2000
        if k*q<1: continue
        for qq in (q, min(0.5,q*(1+1e-9))):      # also just above lattice points j/k
            j=ceil(k*qq-1e-15); v=pm(k,qq,j)*sqrt(k*qq)
            if v<worst[0]: worst=(v,k,qq,j)
    for j in range(1,k//2+1):                    # q just above j/k: ceil jumps to j+1
        qq=j/k*(1+1e-7)
        if qq<=0.5 and k*qq>=1:
            v=pm(k,qq,j+1)*sqrt(k*qq)
            if v<worst[0]: worst=(v,k,qq,j+1)
print("min of P(Bin(k,q)=ceil(kq))*sqrt(kq):",worst)
# the full constant of Section 5: P(Bin=j)(1-q)^r * sqrt(q/D) with k=ceil(1/D), r=ceil(1/q) (r=0 if j=kq)
w2=(9,)
for D in [0.5/x for x in (1,1.3,2,3.7,5,10,33,100,1000)]:
    for i in range(1,400):
        q=D+(0.5-D)*i/399 if D<0.5 else 0.5
        k=ceil(1/D-1e-12); j=ceil(k*q-1e-12); r=0 if abs(j-k*q)<1e-12 else ceil(1/q-1e-12)
        v=pm(k,q,j)*(1-q)**r*sqrt(q/D)
        if v<w2[0]: w2=(v,D,q,k,j,r)
print("min of P(Bin(k,q)=j)(1-q)^r sqrt(q/D):",w2)
