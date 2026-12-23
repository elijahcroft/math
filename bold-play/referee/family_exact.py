# Exact check (Fractions) of the referee's extended families.
# r<1:  rho<r, 1/2<w<=1/(1+r), (1-r)(1-w)^2 < (1+a) r^2 w(2w-1)  [always true at fair w]
#       t1=rho(1+r rho^m), t2=rho^(m+d+1), f=rho(t1+r t2), s=rho(t1-t2), with
#       rho(1+rho^d)<1 and rho(1+r rho^m+r rho^(m+d))<1.
# r>1:  rho<1/2, 1/(1+r(1+a)) < w <= 1/(1+r);  t1=rho(1+r rho^m), t2=rho^(m+1), rho(1+2 r rho^m)<1.
import random, sys
from boldlib import *
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
def rnd(lo,hi,den=200):
    return F(random.randint(int(lo*den)+1,int(hi*den)-1),den)
nlt=ngt=0; worst=None
for trial in range(400):
    if trial%2==0:
        r=rnd(0.62,1); 
        if r*(1+r)<=1: continue
        amax=min(r, r*(1+r)-1)
        a=F(random.randint(1,199),200)*amax
        A=1+a; rho=A/(1+r); assert rho<r
        wf=1/(1+r)
        if random.random()<0.5: w=wf
        else:
            # subfair: need (1-r)(1-w)^2 < A r^2 w(2w-1)
            w=wf-(wf-F(1,2))*F(random.randint(1,99),100)
            if not ((1-r)*(1-w)**2 < A*r*r*w*(2*w-1)): continue
        d=1
        while rho*(1+rho**d)>=1: d+=1
        m=1
        while rho*(1+r*rho**m+r*rho**(m+d))>=1: m+=1
        t1=rho*(1+r*rho**m); t2=rho**(m+d+1)
        f=rho*(t1+r*t2); s=rho*(t1-t2)
        assert 0<s<min(f,(A-f)/r) and (f+r*s)/A==t1 and (f-s)/A==t2
        dl,dh=dev(f,s,r,a,w,2*m+2*d+40) if trial%2==0 else dev(f,s,r,a,w,2*m+40); bl,bh=Vb(f,r,a,w,(2*m+2*d+40) if trial%2==0 else 2*m+40)
        q=1-w; h=(1-r)/r**2
        D=w*w+q*w**(m+1)+q*w**(m+d+1)
        assert dl==dh==D, ("D formula",r,a,w,m,d,float(dl),float(dh),float(D),float(t1),float(t2))
        # proved lower bound on the gap
        lb=q*w**(m+d-1)*(w*w-q*(w+q*h/A))
        assert lb>0 and dl-bh>=lb*(1-F(1,10**6)), (dl-bh,lb)
        nlt+=1
    else:
        r=rnd(1.01,6,50)
        amax=(r-1)/2
        a=F(random.randint(1,199),200)*amax
        A=1+a; rho=A/(1+r); assert rho<F(1,2)
        wf=1/(1+r); wlo=1/(1+r*A)
        w=wf if random.random()<0.5 else wlo+(wf-wlo)*F(random.randint(1,99),100)
        m=1
        while rho*(1+2*r*rho**m)>=1: m+=1
        t1=rho*(1+r*rho**m); t2=rho**(m+1)
        f=rho*(t1+r*t2); s=rho*(t1-t2)
        assert 0<s<min(f,(A-f)/r) and (f+r*s)/A==t1 and (f-s)/A==t2
        dl,dh=dev(f,s,r,a,w,2*m+2*d+40) if trial%2==0 else dev(f,s,r,a,w,2*m+40); bl,bh=Vb(f,r,a,w,(2*m+2*d+40) if trial%2==0 else 2*m+40)
        q=1-w
        D=w*w+2*q*w**(m+1)
        assert dl==dh==D
        lb=q*w**m*(w-q/(r*A))
        assert lb>0 and dl-bh>=lb*(1-F(1,10**6)), (float(dl-bh),float(lb))
        ngt+=1
print("all assertions passed; r<1 cases:",nlt," r>1 cases:",ngt)
