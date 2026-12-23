# classes: list of (count, integer weight); quota Q integer; wins iff weight>=Q
from fractions import Fraction as F
from math import comb, factorial, lgamma, exp, sqrt, pi
import numpy as np
def ssi_exact(classes,Q):
    """exact SSI per class member: sum over coalitions (size s, weight) without one member."""
    n=sum(c for c,_ in classes); out=[]
    for idx,(ci,wi) in enumerate(classes):
        # poly[s] = dict weight->count, only weights < Q kept
        poly={(0,0):1}
        for j,(c,w) in enumerate(classes):
            c2=c-(j==idx); new={}
            for (s,x),v in poly.items():
                for r in range(c2+1):
                    y=x+r*w
                    if y>=Q: break
                    k=(s+r,y); new[k]=new.get(k,0)+v*comb(c2,r)
            poly=new
        num=0
        for (s,x),v in poly.items():
            if x+wi>=Q: num+=v*factorial(s)*factorial(n-1-s)
        out.append(F(num,factorial(n)))
    return out
def E_exact(classes,Q):
    W=sum(c*w for c,w in classes); s=ssi_exact(classes,Q)
    assert sum(c*x for (c,_),x in zip(classes,s))==1
    return sum(c*abs(x-F(w,W)) for (c,w),x in zip(classes,s))
_gl={}
def gl(m):
    if m not in _gl:
        x,w=np.polynomial.legendre.leggauss(m); _gl[m]=((x+1)/2,w/2)
    return _gl[m]
def binpmf(n,t):
    k=np.arange(n+1); lg=np.array([lgamma(n+1)-lgamma(i+1)-lgamma(n-i+1) for i in k])
    with np.errstate(divide='ignore'):
        return np.exp(lg+k*np.log(t)+(n-k)*np.log1p(-t))
def ssi_float(classes,Q,nodes=None):
    """SSI per class by Gauss quadrature in t (exact up to rounding when nodes>=n/2)."""
    n=sum(c for c,_ in classes); m=nodes or (n//2+1); ts,ws=gl(m)
    W=sum(c*w for c,w in classes); out=np.zeros(len(classes))
    for t,wt in zip(ts,ws):
        q=Q/W; sd=sqrt(sum(c*w*w for c,w in classes)*t*(1-t))
        if abs(t*W-Q)>12*sd+3*max(w for _,w in classes): 
            if min(t,1-t)*n>40: continue
        for idx,(ci,wi) in enumerate(classes):
            d=np.zeros(Q); d[0]=1
            for j,(c,w) in enumerate(classes):
                c2=c-(j==idx)
                if c2==0: continue
                p=binpmf(c2,t); nd=np.zeros(Q)
                for r in range(c2+1):
                    if r*w>=Q: break
                    if p[r]>1e-18: nd[r*w:]+=p[r]*d[:Q-r*w]
                d=nd
            out[idx]+=wt*d[max(0,Q-wi):].sum()
    return out
def E_float(classes,Q,nodes=None):
    W=sum(c*w for c,w in classes); s=ssi_float(classes,Q,nodes)
    return sum(c*abs(x-w/W) for (c,w),x in zip(classes,s)), s
