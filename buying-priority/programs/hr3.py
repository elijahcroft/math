# floating point: comparison step (two start slopes) and full equilibrium by shooting, against FOC through the recursion
import numpy as np
from hr1 import logC
rng=np.random.default_rng(3)
def shoot(s,al,r,m,N=20000):
    # exact piecewise: in t. returns list of (l_i,b_i) ; stops when slope<=0
    t0=0.;L0=al;E0=0.;out=[];n=len(r)
    for i in range(n):
        # on the piece L=L0+s(t-t0): G(t)=int_0^t L^-2, E=G-t/L^2, M=E/t^2 ; find M=m_i
        G0=E0
        f=lambda t:(G0+(t-t0)/(L0*(L0+s*(t-t0)))-t/(L0+s*(t-t0))**2)/t**2-m[i]
        lo=max(t0,1e-14);hi=max(2*lo,1e-6)
        if f(lo)<0 and i==0: return out,None
        while f(hi)>0:
            hi*=2
            if hi>1e200: return out,None
        for _ in range(200):
            mid=(lo+hi)/2
            if f(mid)>0: lo=mid
            else: hi=mid
        b=(lo+hi)/2;Lb=L0+s*(b-t0);out.append((Lb,b));E0=G0+(b-t0)/(L0*Lb);s=s-r[i]/b;t0=b;L0=Lb
        if s<=0 and i<n-1: return out,-1
    return out,s
bad=0;tot=0;worst=0
for _ in range(400):
    n=rng.integers(1,7);r=rng.dirichlet(np.ones(n)*rng.choice([.3,1]))*(1-10**rng.uniform(-2.5,-.02));r=np.maximum(r,1e-4);r*=min(1,.999/r.sum());al=1-r.sum()
    C=np.sort(10**rng.uniform(-1.5,1.5,n));m=1/C # W0=1
    prev=None;sg=[]
    for s in np.exp(np.linspace(-6,6,120))*al**3*m[0]*1.0001:
        if s/al**3<=m[0]: continue
        o,e=shoot(s,al,r,m)
        if len(o)==0: continue
        if prev is not None:
            tot+=1
            for (l1,_),(l0,_) in zip(o,prev): bad+= l1<l0-1e-9
            if len(o)<len(prev): bad+=1
        prev=o;sg.append(0 if e is None else np.sign(e))
    sg=[x for x in sg if x!=0];worst=max(worst,sum(a!=b for a,b in zip(sg,sg[1:])))
print('pairs of start slopes',tot,'order violations',bad,'largest number of sign changes of the end slope',worst)
