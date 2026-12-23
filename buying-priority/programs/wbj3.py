# limit game (light traffic): J2(t)/s=2[1/(1+t)+r x/(x+t)]+..., alpha P=2[1/4+r x/(1+x)^2], high precision
import numpy as np
from mpmath import mp,mpf,exp,log
mp.dps=60
from wbj1 import W,V,D
Z=np.concatenate([[0.],np.exp(np.linspace(-14,14,4001))]);bad=0;rng=np.random.default_rng(0)
for _ in range(4000):
    rho=rng.uniform(.01,.99);al=rng.uniform(.02,.99);w=W([rho],[1.]);d=D(0,[rho],[1.],w)
    c=V(Z,[rho],[1.],w)-w[0]+d/al*(Z**al-1);crit=al-(1-rho)/(2-rho)
    if abs(crit)>1e-3 and ((c.min()>-1e-9)!=(crit>0)): bad+=1
print('one class: disagreements with alpha>=(1-rho)/(2-rho):',bad,'of 4000')
for al,r in(('0.55','1e-3'),('0.7','1e-4'),('0.8','1e-7'),('0.9','1e-18'),('0.95','1e-40')):
    al=mpf(al);r=mpf(r);ts=(1-al)/al;s0=ts**(al-1)/(4*al*al)
    eA=4*al*(1-al)-1/(2*(1-al));eB=-(1+1/(2*al))/(2*(1-al))
    P=lambda x:2*(mpf(1)/4+r*x/(1+x)**2)/al
    def reg(x,s):
        d2=2*(x/(1+x)**2+r/4) # own first-order condition: al P x^al = s d2  is imposed through s when needed
        V2=lambda t:2*(1/(1+t)+r*x/(x+t))
        return min(s*(V2(mpf(0))-V2(x))-P(x)*x**al, s*(V2(ts)-V2(x))+P(x)*(ts**al-x**al))
    for f in(mpf('0.25'),mpf('0.5'),mpf('0.75')):
        s=s0*(1+r*(eB+f*(eA-eB)))
        # all solutions x of the first-order condition for this s, by sign changes on a fine log grid
        h=lambda x:s*2*(x/(1+x)**2+r/4)-al*P(x)*x**al
        g=[exp(-mpf(k)/8) for k in range(int(8*(abs(log(r))*2+20)),-80,-1)];roots=[]
        for a,b in zip(g,g[1:]):
            if h(a)*h(b)<0:
                for _ in range(150):
                    c=(a+b)/2
                    if h(a)*h(c)<=0:b=c
                    else:a=c
                roots.append(a)
        print('alpha',mp.nstr(al,3),'r',mp.nstr(r,3),'place',mp.nstr(f,3),'candidates x:',[mp.nstr(x,6) for x in roots],'best deviation / r:',[mp.nstr(reg(x,s)/r,5) for x in roots],flush=True)
