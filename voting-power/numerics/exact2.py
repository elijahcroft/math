# exact: K voters of weight L, u voters of weight 1, quota Q.  P(pivot light)= sum over i L + j = Q-1 of C(i+j,i) C(n-1-i-j,K-i)/C(n,K)
from fractions import Fraction as F
from math import comb,sqrt,pi
from core import ssi_exact
def Pl(K,L,u,Q):
    n=K+u; s=0
    for i in range(K+1):
        j=Q-1-i*L
        if 0<=j<=u-1: s+=comb(i+j,i)*comb(n-1-i-j,K-i)
    return F(s,comb(n,K))
def E(K,L,u,Q): W=K*L+u; return 2*abs(Pl(K,L,u,Q)-F(u,W)),W
for (K,L,u,Q) in [(5,4,3,11),(6,5,7,18),(4,3,9,10)]:
    s=ssi_exact([(K,L),(u,1)],Q); assert u*s[1]==Pl(K,L,u,Q)
if __name__=="__main__":
    print("bounded integer weights, K=8 L^2 heavies, best u, quota near half: exact E/(L D)")
    for L in (2,4,8,16):
        K=8*L*L; best=(0,)
        for u in sorted({1,2,L,L*L//8,L*L//4,L*L//2,L*L}-{0}):
            for Q in range((K*L+u)//2-L//2,(K*L+u)//2+L//2+1, max(1,L//8)):
                e,W=E(K,L,u,Q); r=e*W/(L*L)
                if r>best[0]: best=(r,u,Q,W,float(e)/sqrt(L/W))
        print(L,K,"E/(LD)=",float(best[0]),"u,Q,W=",best[1:4],"E/sqrt(D)=",best[4],flush=True)
    print("light weight -> 0 family: k even heavies, u ones, weight L=u^2, quota (k/2)L+(u+1)/2 ; limit sqrt(8/pi)=",sqrt(8/pi))
    for k in (10,40,160,400):
        for u in (4*k+1,16*k+1):
            L=u*u; Q=k//2*L+(u+1)//2; e,W=E(k,L,u,Q); print(k,u,"E/sqrt(D)=",float(e)/sqrt(L/W),flush=True)
