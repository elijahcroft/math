# largest gain: one fast server family (any k) and general allocations (k<=7), floating point
import numpy as np
def onefast_beta(k,rho,t):
    # server 1 rate d1=1-(k-1)t, k-1 servers rate t; states (b,m)
    d1=1-(k-1)*t; n=2*k; A=np.zeros((n,n)); idx=lambda b,m:b*k+m
    def add(a,b,r): A[b,a]+=r; A[a,a]-=r
    for m in range(k):
        add(idx(0,m),idx(1,m),rho)
        if m<k-1: add(idx(1,m),idx(1,m+1),rho)
        add(idx(1,m),idx(0,m),d1)
        if m>0:
            add(idx(1,m),idx(1,m-1),m*t); add(idx(0,m),idx(0,m-1),m*t)
    A[-1]=1; y=np.zeros(n); y[-1]=1
    return np.linalg.solve(A,y)[idx(1,k-1)]
def erl(k,rho):
    a=k*rho;b=1.
    for n in range(1,k+1): b=a*b/(n+a*b)
    return b
def f(k,rho):
    b0,b1=erl(k-1,rho),erl(k,rho); return k+(1-b0)/(b0-b1)
if __name__=="__main__":
    for rho in (0.05,0.2,0.4,0.5):
        for k in (5,8,12,20,40,80):
            if erl(k,rho)<1e-9: continue
            e=f(k+1,rho); Zb=(e-k)*(1-erl(k,rho))
            best=max(((e-1/t)*(1-onefast_beta(k,rho,t))-Zb,x) for x in np.arange(0,4,0.02) for t in [1/(k+x)])
            print(rho,k,"e",round(e,2),"Zbar",round(Zb,3),"gain",round(best[0],4),"x",round(best[1],2),"rel",best[0]/Zb)
