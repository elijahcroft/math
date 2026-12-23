# macroscopic limit: r = n^2 G''/G, G = u v ; minimise over all completely monotone phi (two atoms + atom at infinity)
import numpy as np
def nx(x): return x/(-np.expm1(-x))
def s(x): return x/np.expm1(x)
def t(x): return x*x/np.expm1(x)
xs=np.concatenate([np.geomspace(1e-4,0.1,40),np.linspace(.11,12,240),[15,20,40]])
S=s(xs);T=t(xs);X=nx(xs)
al=np.linspace(0,1,101)
best=(9,)
for u in np.concatenate([np.geomspace(1e-3,.1,15),np.linspace(.12,12,120)]):
    n=nx(u); su=s(u);tu=t(u)
    A=-(tu-2*su*(1-su))/(1-su)**3
    m=(9,)
    for a in al:
        N=a*X[:,None]+(1-a)*X[None,:]
        ss=a*S[:,None]+(1-a)*S[None,:]; tt=a*T[:,None]+(1-a)*T[None,:]
        r=A-(tt-2*ss*(1-ss))/(1-ss)**3+2/((1-su)*(1-ss))
        r=np.where(N<=n+1e-12,r,9e9)
        i=np.unravel_index(np.argmin(r),r.shape)
        if r[i]<m[0]: m=(r[i],a,xs[i[0]],xs[i[1]],N[i])
    if m[0]<best[0]: best=m+(u,n); print('u=%.4f n=%.4f min r=%.5f'%(u,n,m[0]),m[1:],flush=True)
print(best)
