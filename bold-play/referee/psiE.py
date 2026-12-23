# Second, independent test of excessivity in the fair case, in "value coordinates":
# bold optimal  <=>  (E): psi(w u1 + q u2) <= A (w psi(u1) + q psi(u2)) for 0<=u2<=u1<=1,
# psi = continuous inverse of the bold value.  psi is continuous, so a uniform grid is a fair test.
import numpy as np, sys, time
from psi import psi
def maxviol(r,a,N=2000):
    w=1/(1+r); q=1-w; A=1+a
    g=np.arange(N+1)/N; P=psi(g,w,A)
    best=-1; arg=None
    for i0 in range(0,N+1,250):
        U1=g[i0:i0+250][:,None]; U2=g[None,:]
        ok=U2<=U1
        lhs=psi(w*U1+q*U2,w,A)
        v=np.where(ok,lhs-A*(w*P[i0:i0+250][:,None]+q*P[None,:]),-9)
        k=np.unravel_index(np.argmax(v),v.shape)
        if v[k]>best: best=v[k]; arg=(g[i0+k[0]],g[k[1]])
    return best,arg
if __name__=="__main__":
    t=time.time()
    for r in [float(x) for x in sys.argv[1].split(',')]:
        b=r*r+r-1
        As=[0.02*r,0.2*r,0.5*r,0.8*r,0.97*r]
        if b>0: As+= [0.3*b,0.9*b,0.999*b,1.001*b,1.05*b,b+0.3*(r-b)]
        for a in sorted(As):
            if not 0<a<r: continue
            m,arg=maxviol(r,a)
            print("r=%.3f a=%.5f rho-r=%+.5f  max viol of (E) = %+.2e at u=(%.4f,%.4f)  %s"%(r,a,(1+a)/(1+r)-r,m,arg[0],arg[1],"VIOLATION" if m>1e-9 else ""),flush=True)
    print("time %.0fs"%(time.time()-t))
