# strong-stable (pushed-candidate) orbit followed backwards from n=0 to n=1; floating point
from math import sqrt
def run(mb,kap,m1=None,h=2e-4):
    c=2*sqrt(1-mb)
    if m1 is None: m1=mb
    q0=(c+sqrt(max(0,c*c-4*(1-m1))))/2
    n=1e-6
    mp=(kap/c)*m1*(1-m1)/q0; w1=-(1-m1)+mp
    # q1: q1*(q0 + (2q0-c)) = -w1   (order n)
    q1=-w1/(q0+2*q0-c)
    q=q0+q1*n; m=m1-mp*n
    def f(n,q,m):
        return -(q*q-c*q+(1-n)*(1-m))/(q*n), -(kap/c)*m*(1-m)/q
    # step in log n first
    from math import log,exp
    L=log(n); 
    def fl(L,q,m):
        n=exp(L); a,b=f(n,q,m); return a*n,b*n
    while L<0:
        d=min(2e-3 if L<-3 else 5e-4,-L)
        k1=fl(L,q,m); 
        try:
            k2=fl(L+d/2,q+d/2*k1[0],m+d/2*k1[1]); k3=fl(L+d/2,q+d/2*k2[0],m+d/2*k2[1]); k4=fl(L+d,q+d*k3[0],m+d*k3[1])
        except ZeroDivisionError: return -1,exp(L),m
        q+=d*(k1[0]+2*k2[0]+2*k3[0]+k4[0])/6; m+=d*(k1[1]+2*k2[1]+2*k3[1]+k4[1])/6; L+=d
        if q<=0 or m<0: return -1,exp(L),m
        if L>-1e-12: break
    return 1,q,m
if __name__=='__main__':
    for mb in (0.1,0.25,0.5,0.6,2/3,0.7,0.75,0.8,0.85,0.9,0.95,0.98,0.99,0.999,0.9999):
        ks=(1-mb)/mb; lo,hi=0,200*ks
        if run(mb,hi)[0]>0: print(mb,'no threshold below 200'); continue
        for _ in range(28):
            mid=(lo+hi)/2
            if run(mb,mid)[0]>0: lo=mid
            else: hi=mid
        print('mbar %.4f  kappa*=%.5g  threshold/kappa* = %.5f   threshold*mbar=%.5f'%(mb,ks,lo/ks,lo*mb/(1-mb)),flush=True)
