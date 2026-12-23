# all quotas at once: dev[i][Q] = c_i*(SSI_i(Q) - a_i/W) for Q=1..W
import numpy as np, sys, time
from ev import gl, ssi_fft
from math import sqrt, comb
from fractions import Fraction as F
def dev_allq(classes,nodes=None):
    n=sum(c for c,_ in classes); W=sum(c*a for c,a in classes)
    m=nodes or n//2+1; ts,tw=gl(m)
    N=1
    while N<W+2: N*=2
    k=np.arange(N//2+1); out=np.zeros((len(classes),W+1))
    base=[np.exp(-2j*np.pi*k*a/N)-1 for _,a in classes]
    for t,wt in zip(ts,tw):
        logs=[np.log(1+t*b) for b in base]
        tot=sum(c*l for (c,_),l in zip(classes,logs))
        for i,(c,a) in enumerate(classes):
            pmf=np.fft.irfft(np.exp(tot-logs[i]),N)[:W+1]
            cs=np.concatenate([[0.0],np.cumsum(pmf)])      # cs[j]=P(S<j)
            Q=np.arange(1,W+1)
            out[i,1:]+=wt*(cs[Q]-cs[np.maximum(Q-a,0)])
    for i,(c,a) in enumerate(classes): out[i]=c*(out[i]-a/W)
    return out
def report(name,classes,light,qs=(0.1,0.25,0.5),win=None):
    """light = indices of the light classes. For each q: max over quotas in a window around qW."""
    t0=time.time(); W=sum(c*a for c,a in classes); D=max(a for c,a in classes)/W; n=sum(c for c,_ in classes)
    d=dev_allq(classes); E=np.abs(d).sum(0); Ls=np.abs(d[light]).sum(0); Lb=np.abs(d[light].sum(0))
    print(f"{name}: n={n} W={W} 1/D={1/D:.1f} light weight share={sum(classes[i][0]*classes[i][1] for i in light)/W:.4g}  ({time.time()-t0:.0f}s)")
    Qa=np.arange(W+1); p=np.minimum(Qa,W-Qa)/W
    with np.errstate(divide='ignore',invalid='ignore'):
        rE=E*np.sqrt(p/D); rL=Ls*np.sqrt(p/D); rB=Lb*np.sqrt(p/D)
    for q in qs:
        w=win or max(a for c,a in classes)*3
        lo,hi=max(1,int(q*W)-w),min(W-1,int(q*W)+w); sl=slice(lo,hi+1)
        j=lo+int(np.argmax(rL[sl])); j2=lo+int(np.argmax(rE[sl])); j3=lo+int(np.argmax((Ls-Lb)[sl]))
        print(f"  q~{q}: max sum_light|SSI-w|*sqrt(p/D)={rL[j]:.4f} at Q={j} (block {rB[j]:.4f});  max E*sqrt(p/D)={rE[j2]:.4f} at Q={j2} [E*sqrt(q(1-q)/D)={E[j2]*sqrt(j2*(W-j2))/W/sqrt(D):.4f}];  max (sum-block)*sqrt(p/D)={(Ls-Lb)[j3]*sqrt(p[j3]/D):.4f} at Q={j3}")
    lo,hi=int(D*W)+1,W-int(D*W)-1
    j=lo+int(np.nanargmax(rE[lo:hi+1])); print(f"  all quotas with D<=p: max E*sqrt(p/D)={rE[j]:.4f} at Q={j} (q={j/W:.4f}); max light sum*sqrt(p/D)={np.nanmax(rL[lo:hi+1]):.4f}",flush=True)
    return d
if __name__=="__main__":
    # check against the closed form of the two-class game (vote_b (A1)), exact fractions
    K,M,m1,s,r=40,400,80,20,40; Q=s*M+r; W=K*M+m1
    P=F(comb(s+r-1,s)*comb(K-s+m1-r,K-s),comb(K+m1,K)); Eex=2*abs(P-F(m1,W))
    d=dev_allq([(K,M),(m1,1)]); print("two-class closed form",float(Eex),"fft",np.abs(d[:,Q]).sum())
    # all-quota routine against the single-quota one
    cl=[(7,13),(5,4),(9,1),(3,2)]; d=dev_allq(cl); W=sum(c*a for c,a in cl)
    for Q in (5,40,77,100):
        s=ssi_fft(cl,Q); print(Q,max(abs(c*(x-a/W)-d[i,Q]) for i,((c,a),x) in enumerate(zip(cl,s))))
