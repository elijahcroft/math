# Step 2a of the proof (README.md): d/dgam and d/dtau of E[f(X_lam) ; 1 in S], full enumeration against central differences (floating point)
import math
from collections import defaultdict
import check_brute as B
def G(n,law,lam,gam,tau,f):
    rl={t:math.exp(-lam*t) for t,_ in law}; rg={t:math.exp(-gam*t) for t,_ in law}
    j,ES,pid,idx,ind,W1=B.run(n,law,rl,rg,math.exp(-tau))
    val=sum(q*f(xl) for (D,xl),q in ind.items())
    dg=-sum(W1[k]*bin(k[0]).count('1')*f(k[1]) for k in ind)
    dt=-sum(q*bin(k[0]).count('1')*f(k[1]) for k,q in ind.items())
    return val,dg,dt
B.F=float
for law in ([(1.0,1.0)],[(0.0,0.7),(4.0,0.3)],[(0.2,0.9),(9.0,0.1)]):
    for lam,gam,tau in ((0.2,0.5,0.3),(0.4,0.41,1.5),(0.05,2.0,0.05)):
        for f in (lambda x:1.0,lambda x:float(x),lambda x:float(x>=3)):
            h=1e-4; n=3
            v,dg,dt=G(n,law,lam,gam,tau,f)
            ng=(G(n,law,lam,gam+h,tau,f)[0]-G(n,law,lam,gam-h,tau,f)[0])/(2*h)
            nt=(G(n,law,lam,gam,tau+h,f)[0]-G(n,law,lam,gam,tau-h,f)[0])/(2*h)
            assert abs(ng-dg)<1e-6 and abs(nt-dt)<1e-6,(ng,dg,nt,dt)
print('derivative identities agree')
