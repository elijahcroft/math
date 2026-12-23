# Family: rho=(1+a)/(1+r), f=rho^2(1+r rho+r rho^2), s=rho^2(1+r rho-rho^2), h=(1-r)/r^2.
# Condition C: rho(1+r rho+r rho^2)<1.  Claim: D = w^2(2-w^2), V_B(f)=w[1-(1-w)^3(1-V_B(h))], V_B(h)<=h/(1+a);
# at w=1/(1+r): D-V_B(f) >= w^2(1-w)(2w-1) a/(1+a) > 0.
from bold_verify2 import V_bold, Q
import random
random.seed(11); n=0; tight=9; wl=[]
while n<250:
    q=random.randint(2,40); r=Q(random.randint(1,q-1),q); a=Q(random.randint(1,60),random.choice([100,200,1000]))
    if a>=r: continue
    rho=(1+a)/(1+r)
    if rho*(1+r*rho+r*rho**2)>=1: continue
    w=1/(1+r); f=rho**2*(1+r*rho+r*rho**2); s=rho**2*(1+r*rho-rho**2); h=(1-r)/r**2
    assert 0<h<1 and 0<s<min(f,(1+a-f)/r)
    assert (f+r*s)/(1+a)==rho*(1+r*rho) and (f-s)/(1+a)==rho**3
    N=40
    for ww in (w,(w+Q(1,2))/2,Q(1,2)):          # structure holds for every w
        L,U=V_bold(rho*(1+r*rho),r,a,ww,3); assert L==U==ww+(1-ww)*ww
        L,U=V_bold(rho**3,r,a,ww,4); assert L==U==ww**3
        Lh,Uh=V_bold(h,r,a,ww,N); Lf,Uf=V_bold(f,r,a,ww,N+4)
        assert Lh<=h/(1+a)
        assert Lf<=ww*(1-(1-ww)**3*(1-Uh)) and Uf>=ww*(1-(1-ww)**3*(1-Lh))
    D=w*w*(2-w*w); Lf,Uf=V_bold(f,r,a,w,N+4)
    lb=w*w*(1-w)*(2*w-1)*a/(1+a); assert D-Lf>=lb>0
    assert w*(2-w*w)==1-(1-w)**3*(1-h)
    n+=1
print("family checked on",n,"random (r,a), all assertions hold")
# headline example
r,a,w=Q(4,5),Q(1,50),Q(5,9); rho=(1+a)/(1+r); f=rho**2*(1+r*rho+r*rho**2); s=rho**2*(1+r*rho-rho**2)
L,U=V_bold(f,r,a,w,80); D=w*w*(2-w*w); print("r=4/5,a=1/50,w=5/9 rho",rho,"f",f,float(f),"s",s,float(s),"D",D,float(D),"bold in [%.10f,%.10f]"%(L,U),"gain>=",float(D-U))
# strictly subfair w for same r,a,f,s
for k in range(556,540,-1):
    ww=Q(k,1000); 
    if ww>w: continue
    L,U=V_bold(f,r,a,ww,80); D=ww*ww*(2-ww*ww); print(ww,"subfair" if ww<w else "", "%.6f"%float(D-U),"PROVED" if D>U else ("bold better" if D<L else "?"))
    if D<=U: break
