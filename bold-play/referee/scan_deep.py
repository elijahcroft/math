# deeper, chunked version of scan.py; prints max of Phi (conservative) over jump-point target pairs
import sys, time, numpy as np
from scan import Vvec, jump_points
def scan_deep(r,a,w=None,depth=12,eps=1e-11,chunk=400,maxpts=3000):
    if w is None: w=1/(1+r)
    A=1+a; rho=A/(1+r)
    d=6
    while d<60:
        xs2,vs2=jump_points(r,a,w,d+1)
        if len(xs2)>maxpts: break
        d+=1
    xs,vs=jump_points(r,a,w,d)
    best=(-1,0,0,0)
    for i0 in range(0,len(xs),chunk):
        T1=xs[i0:i0+chunk][:,None]; V1=vs[i0:i0+chunk][:,None]
        T2=xs[None,:]; V2=vs[None,:]
        f=rho*(T1+r*T2); ok=(T2<T1)&(f<1-1e-12)
        if not ok.any(): continue
        T1b=np.broadcast_to(T1,f.shape)[ok]; T2b=np.broadcast_to(T2,f.shape)[ok]
        dv=(w*V1+(1-w)*V2)[ok]; ff=f[ok]
        phi=dv-Vvec(ff*(1+eps),r,a,w)
        i=np.argmax(phi)
        if phi[i]>best[0]: best=(phi[i],T1b[i],T2b[i],ff[i])
    return best,len(xs),d
if __name__=="__main__":
    specs=sys.argv[1:]
    if specs[0]=="grid":
        rs=[float(x) for x in specs[1].split(',')]; specs=[]
        for r in rs:
            lo=max(0.0,r*r+r-1)
            for k in [0.001,0.01,0.03,0.1,0.2,0.35,0.5,0.7,0.9]:
                specs.append("%r,%r"%(r,lo+k*(r-lo)))
    for spec in specs:
        r,a=map(float,spec.split(','))
        t=time.time(); b,n,d=scan_deep(r,a)
        print("r=%.4f a=%.4f rho=%.4f rho>=r:%s  maxPhi=%+.2e  pts=%d depth=%d  %.0fs"%(r,a,(1+a)/(1+r),(1+a)/(1+r)>=r,b[0],n,d,time.time()-t),flush=True)
