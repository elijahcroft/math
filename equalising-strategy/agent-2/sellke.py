# fixed boundary U_1<=U_2<=...: Y_n = min{k>=1: #(n-1 uniforms <= U_k) <= k-1}; test convexity of n E Y_n
import random, sys
from fractions import Fraction as F
from math import comb
def EY(U, n):
    # U list length >= n ; returns E Y_n exactly
    m=n-1
    # state: j = number of points <= U_k, prob
    # multinomial sequentially: given j points below U_{k-1}, remaining m-j points each fall in (U_{k-1},U_k] w.p. (U_k-U_{k-1})/(1-U_{k-1})
    dist={0:F(1)}; prev=F(0); ey=F(0)
    for k in range(1,n+1):
        u=U[k-1]
        p = (u-prev)/(1-prev) if prev<1 else F(0)
        nd={}
        for j,pr in dist.items():
            rem=m-j
            for t in range(rem+1):
                w=pr*comb(rem,t)*p**t*(1-p)**(rem-t)
                if w==0: continue
                jj=j+t
                if jj<=k-1: ey+=k*w
                else: nd[jj]=nd.get(jj,0)+w
        dist=nd; prev=u
        if not dist: break
    return ey
if __name__=="__main__":
    random.seed(int(sys.argv[1])); worst=None
    for trial in range(400):
        N=random.randint(3,9)
        mode=random.random()
        if mode<0.5:
            U=sorted(F(random.randint(0,20),20) for _ in range(N+1))
        else:
            U=[]; cur=F(1)
            for _ in range(N+1):
                cur*=F(random.choice([0,1,5,10,15,19,20,20]),20); U.append(1-cur)
        U=[min(u,F(999,1000)) for u in U]
        a=[0]+[n*EY(U,n) for n in range(1,N+2)]
        for n in range(1,N+1):
            d=a[n+1]-2*a[n]+a[n-1]
            if worst is None or d<worst[0]:
                worst=(d,n,U); 
                if d<0: print("NEG",float(d),n,[str(u) for u in U])
    print(worst[0],worst[1])
