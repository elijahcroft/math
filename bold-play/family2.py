# r>1, w=1/(1+r) fair. rho=(1+a)/(1+r), f=rho^2(1+2 r rho), s=rho^2(1+(r-1)... ) from targets t1=rho(1+r rho), t2=rho^2
# D=w^2(1+2wb); V_B(f)=w[1-wb^2(1-V_B(1/r))]; V_B(1/r)<= (1/r)/(1+a)  => D-V_B(f) >= w^2 wb a/(1+a) >0, if rho(1+2 r rho)<1
from bold_verify2 import V_bold,Q
import random,math
random.seed(4); n=0; below=0
while n<250:
    q=random.randint(1,20); r=1+Q(random.randint(1,40),q); a=Q(random.randint(1,80),random.choice([100,300,2000])); rho=(1+a)/(1+r)
    if a>=r or rho*(1+2*r*rho)>=1: continue
    w=1/(1+r); wb=1-w; t1=rho*(1+r*rho); t2=rho**2; f=rho*(t1+r*t2); s=rho*(t1-t2)
    assert f==rho**2*(1+2*r*rho) and (f+r*s)/(1+a)==t1 and (f-s)/(1+a)==t2 and 0<s<min(f,(1+a-f)/r) and f<1
    for ww in (w,w*Q(9,10)):
        b=1-ww
        assert V_bold(t1,r,a,ww,3)==(ww+b*ww,)*2 and V_bold(t2,r,a,ww,3)==(ww**2,)*2
        Lh,Uh=V_bold(1/r,r,a,ww,30); Lf,Uf=V_bold(f,r,a,ww,33)
        assert Lh<=(1/r)/(1+a) and Lf<=ww*(1-b*b*(1-Uh)) and Uf>=ww*(1-b*b*(1-Lh))
    D=w*w*(1+2*wb); Lf,Uf=V_bold(f,r,a,w,33); assert D-Lf>=w*w*wb*a/(1+a)>0
    assert w*(1+2*wb)==1-wb**2*(1-1/r)
    K=0
    while wb**(K+1)>=w: K+=1       # K=floor(ln w/ln wb), exact
    if K>=1:
        # a<abar  <=> (rho)^K * r^(K+1) <1
        below+= rho**K*r**(K+1)<1
    n+=1
print("r>1 family:",n,"cases ok; of these a<abar in",below)
