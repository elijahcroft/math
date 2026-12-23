# Theorem U: criterion (*) |G'(u)| > (b+w0)(4b+u) e^{-2b^2-2bu}/(1-e^{-4b^2})  => positive gain with floor at -b.
# (i) exact threshold eps_+(b) of (*), compared with eps_-(b)=(2b^2/al)e^{-2b^2-2al b} of Theorem L and the PDE solver;
# (ii) check of the corollary: (*) holds whenever (1+2/b) eps_-(b) <= eps <= 0.1, b>=1.25;
# (iii) Monte Carlo of the strategy of Theorem U for one case (sanity check of the probability bound).
import math, numpy as np
from math import erfc, sqrt, pi, exp
al=0.8399236756923727; kap=1-al*al; w0=kap*sqrt(pi/2)
h=lambda u: sqrt(2*pi)*exp(u*u/2)*0.5*erfc(-u/sqrt(2))
G=lambda z: kap*h(z)-z
G1=lambda z: kap*(z*h(z)+1)-1
def star(b,eps):
    u=al-eps
    return -G1(u) - (b+w0)*(4*b+u)*exp(-2*b*b-2*b*u)/(1-exp(-4*b*b))
print(' b    eps_-(b)      eps_+(b) from (*)   ratio   (1+2/b)')
for b in [1.0,1.25,1.5,2,2.5,3,4,5,6]:
    em=(2*b*b/al)*exp(-2*b*b-2*al*b)
    lo,hi=em*0.5,em*20
    for _ in range(200):
        mid=(lo+hi)/2
        if star(b,mid)>0: hi=mid
        else: lo=mid
    print('%4.2f  %.6e  %.6e  %.4f  %.4f'%(b,em,hi,hi/em,1+2/b))
bad=0;cnt=0
for b in np.linspace(1.25,8,271):
    em=(2*b*b/al)*exp(-2*b*b-2*al*b)
    e0=(1+2/b)*em
    if e0>0.1: continue
    for eps in np.exp(np.linspace(math.log(e0),math.log(0.1),400)):
        cnt+=1
        if not star(b,eps)>0: bad+=1
print('corollary check: cases',cnt,'failures',bad)
# G'' and G''' facts used: G''(u)>=2al-G'''(al)*eps, |G'(al-eps)|<=2 al eps
G3al=kap*(2*al*h(al)+(1+al*al)*(al*h(al)+1)+1)
ok=all(-G1(al-e)<=2*al*e+1e-15 and -G1(al-e)>=e*(2*al-G3al*e)-1e-15 for e in np.linspace(1e-6,0.8,4000))
print("bounds e(2al-G'''(al)e) <= |G'(al-e)| <= 2 al e on (0,0.8]:",ok,' G3(al)=',G3al)
