# (1) one class: equilibrium iff alpha>=(1-rho)/(2-rho). (2) two classes: gap in the cost ratio for alpha in (1/2,1)
import numpy as np
from wbj1 import W,V,D,Z,scan
bad=0
rng=np.random.default_rng(0)
for _ in range(4000):
    rho=rng.uniform(.01,.99);al=rng.uniform(.02,.99);w=W([rho],[1.]);d=D(0,[rho],[1.],w)
    c=V(Z,[rho],[1.],w)-V(1.,[rho],[1.],w)+d/al*(Z**al-1)
    crit=al-(1-rho)/(2-rho)
    if abs(crit)>1e-3 and ((c.min()>-1e-9)!=(crit>0)): bad+=1
print('one class: disagreements with the criterion',bad,'of 4000')
for al in(.55,.6,.7,.8,.9,.95):
    ts=(1-al)/al;s0=ts**(al-1)/(4*al*al)
    for r1,r in((.002,.05),(.02,.1)):
        r2=r1*r
        etaA=4*al*(1-al)-1/(2*(1-al));etaB=-(1+1/(2*al))/(2*(1-al))
        xs=np.unique(np.concatenate([np.exp(np.linspace(-30,0,1500)),ts*np.exp(np.linspace(-1.0,1.0,1500))]));xs=xs[xs<=1]
        o=scan((r1,r2),al,xs);ok=np.array([(a[0],a[1]) for a in o if a[2]>-1e-13 and a[3]>-1e-13])
        low=ok[ok[:,0]<ts*.5];high=ok[ok[:,0]>=ts*.5]
        print('alpha',al,'loads',(r1,r2),'low branch s<=%.5f'%low[:,1].max(),'high branch s>=%.5f'%high[:,1].min(),'| predicted %.5f %.5f'%(s0*(1+etaB*r),s0*(1+etaA*r)),flush=True)
