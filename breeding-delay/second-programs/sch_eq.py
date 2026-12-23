# checks each step of the proof of the equal-mortality case (floating point)
# u=1+s*tau (s = mean b), k=|b1-b2|/(b1+b2), w=k(1-1/u), c=1-2d, a=1-d, S=sqrt(d^2+c w^2), rho = u(a+S), Q=u^2 (ln rho)''_u
import numpy as np
rng=np.random.default_rng(5); worst_id=0; badpat=0; badconc=0; badmono=0; badder=0; n=0
for _ in range(20000):
    d=rng.random() if rng.random()<.7 else 10**rng.uniform(-5,0); k=rng.random() if rng.random()<.8 else 1.0
    a=1-d;c=1-2*d
    u=1+np.logspace(-6,6,1500); w=k*(1-1/u); S=np.sqrt(d*d+c*w*w)
    b1,b2=1+k,1-k; t=u-1; g1,g2=1+b1*t,1+b2*t
    lam=a*(g1+g2)/2+np.sqrt(np.maximum((a*(g1+g2)/2)**2-c*g1*g2,0)); worst_id=max(worst_id,np.max(abs(lam/(u*(a+S))-1)))
    p1=c*w/(S*(a+S)); p2=c*(d*d*(a+2*S)-S**3)/(S**3*(a+S)**2)
    Q=-1+p2*(k-w)**2-2*p1*(k-w)
    # derivative formulas against differences
    f=lambda x:np.log(a+np.sqrt(d*d+c*x*x)); h=1e-4*max(d,1e-3); x=w[(w>2*h)&(w<k-2*h)][::50]
    if len(x) and d>1e-2:
        Sx=np.sqrt(d*d+c*x*x); q2=c*(d*d*(a+2*Sx)-Sx**3)/(Sx**3*(a+Sx)**2); num=(f(x+h)-2*f(x)+f(x-h))/h**2
        badder+=int(np.max(abs(num-q2)/(1+abs(q2)))>1e-2)
    if c<=0: badconc+=int(Q.max()>1e-9)
    else:
        sg=(Q>1e-9).astype(int); badpat+=int(np.any(np.diff(sg)>0)); m=Q[:-1]>=1e-9; badmono+=int(np.any((np.diff(Q)>1e-9)[m]))
    n+=1
print('cases',n,'| largest relative error of the formula for the eigenvalue',worst_id,'| second derivative formula off:',badder,'| d>=1/2 with Q>0:',badconc,'| d<1/2 with Q returning to positive:',badpat,'| Q not decreasing where Q>=0:',badmono)
