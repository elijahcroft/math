# Referee's own evaluator (written separately from vote_a/core.py).
# classes = [(count, integer weight)], integer quota Q, a set wins iff weight >= Q.
import numpy as np
from fractions import Fraction as F
from math import factorial, sqrt, pi
from itertools import permutations
_gl={}
def gl(m):
    if m not in _gl: _gl[m]=np.polynomial.legendre.leggauss(m)
    x,w=_gl[m]; return (x+1)/2, w/2
def ssi_fft(classes,Q,nodes=None):
    """per-member SSI of each class; Gauss-Legendre in t (exact rule: integrand has degree n-1), pmf by FFT."""
    n=sum(c for c,_ in classes); W=sum(c*a for c,a in classes)
    m=nodes or n//2+1; ts,tw=gl(m)
    N=1
    while N<W+2: N*=2
    k=np.arange(N//2+1); out=np.zeros(len(classes))
    base=[np.exp(-2j*np.pi*k*a/N)-1 for _,a in classes]
    for t,wt in zip(ts,tw):
        if wt<1e-300: continue
        fac=[1+t*b for b in base]
        logs=[np.log(f) for f in fac]   # may hit log(0) only if t=1/2 exactly and phase=-1
        tot=sum(c*l for (c,_),l in zip(classes,logs))
        for i,(c,a) in enumerate(classes):
            pmf=np.fft.irfft(np.exp(tot-logs[i]),N)
            out[i]+=wt*pmf[max(0,Q-a):Q].sum()
    return out
def E_fft(classes,Q,nodes=None):
    W=sum(c*a for c,a in classes); s=ssi_fft(classes,Q,nodes)
    dev=[c*(x-a/W) for (c,a),x in zip(classes,s)]
    return sum(abs(d) for d in dev), s, dev
def ssi_exact(ws,Q):
    """exact, voter by voter: DP over (size, weight) of coalitions without i."""
    n=len(ws); res=[]
    for i in range(n):
        dp=[dict() for _ in range(n)]; dp[0][0]=1
        for j,a in enumerate(ws):
            if j==i: continue
            for s in range(n-2,-1,-1):
                for x,v in list(dp[s].items()):
                    y=x+a
                    if y<Q: dp[s+1][y]=dp[s+1].get(y,0)+v
        num=sum(v*factorial(s)*factorial(n-1-s) for s in range(n) for x,v in dp[s].items() if x+ws[i]>=Q)
        res.append(F(num,factorial(n)))
    return res
def ssi_brute(ws,Q):
    n=len(ws); cnt=[0]*n
    for p in permutations(range(n)):
        s=0
        for i in p:
            s+=ws[i]
            if s>=Q: cnt[i]+=1; break
    return [F(c,factorial(n)) for c in cnt]
if __name__=="__main__":
    import random
    random.seed(1)
    for _ in range(30):
        n=random.randint(2,7); ws=[random.randint(1,9) for _ in range(n)]; Q=random.randint(1,sum(ws))
        assert ssi_exact(ws,Q)==ssi_brute(ws,Q)
    worst=0
    for _ in range(25):
        cl=[(random.randint(1,6),a) for a in random.sample(range(1,30),random.randint(2,4))]
        ws=[a for c,a in cl for _ in range(c)]; Q=random.randint(1,sum(ws))
        ex=ssi_exact(ws,Q); assert sum(ex)==1
        fl=ssi_fft(cl,Q); idx=0
        for (c,a),x in zip(cl,fl):
            worst=max(worst,abs(float(ex[idx])-x)); idx+=c
    print("brute=exact ok; max |fft-exact| =",worst)
