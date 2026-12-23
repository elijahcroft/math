# cancellation-reduced coefficients: phi(w)=z^3+c2 z^2+c1 z+c0, z=w^2, with c2>0, c0>0 always; e:=1-M is the independent variable
import numpy as np, math
def eq(e,g1,g2,g3,aK,BG,kap,KoG):
    M=1-e; y=g1*g2/(aK*M-g2*e); s=KoG*M*y/g2
    a=s*y*e; b=y*(kap*e+s*g3); c=M*BG-kap*y*g3       # a X^2+b X-c=0, c>0
    X=2*c/(b+np.sqrt(np.maximum(b*b+4*a*c,0))); return M,y,X,s*X/(kap+s*X)
def coef(e,g1,g2,g3,aK,BG,kap,KoG):
    M,y,X,sg=eq(e,g1,g2,g3,aK,BG,kap,KoG)
    F=g2*sg*(g3+e*X); Qb=(g1+y)**2+g3*g3+X*X+2*X*(y+g3); q0=X*g1+g3*(g1+y); q1=g1+y+g3+X
    c2=g2*g2+g1*g1+2*g1*y+g3*g3+2*X*g3+e*(1+M)*(X+y)**2
    a2=-M*(X+y); a1=F-X*M*(g1+g2)-g2*(g1+y)-g3*M*y; a0=g1*F-X*M*g1*g2-g3*g2*(g1+y)
    c1=g2*g2*Qb+q0*q0-a1*a1+2*a0*a2
    s0=g1*F+X*e*g1*g2; c0=s0*(2*g2*q0-s0)
    ok=(aK*M-g2*e>0)&(c2>0)
    B=lambda w:(1j*w+g2)*(q0-w*w+1j*w*q1); A=lambda w:a0-a2*w*w+1j*w*a1
    return c2,c1,c0,A,B,ok,(M,y,X,sg)
def roots(c2,c1,c0,it=70):
    d=c2*c2-3*c1; zc=np.where(c1<0,-c1/(c2+np.sqrt(np.maximum(d,0))),np.nan)   # positive critical point
    f=lambda z:((z+c2)*z+c1)*z+c0
    two=(c1<0)&(f(zc)<0)
    lo=np.log(np.where(two,np.minimum(c0/np.abs(c1),zc)*0.999999,1)); hi=np.log(np.where(two,zc,1.)); l2=hi.copy(); h2=np.log(np.where(two,zc*0+np.sqrt(np.abs(c1))+zc,1.))
    for _ in range(it):
        m=(lo+hi)/2; p=f(np.exp(m))>0; lo=np.where(p,m,lo); hi=np.where(p,hi,m)
        m=(l2+h2)/2; p=f(np.exp(m))<0; l2=np.where(p,m,l2); h2=np.where(p,h2,m)
    return two,np.exp((lo+hi)/4),np.exp((l2+h2)/4)
def params(lg):
    g1,a,g3,k,dd,KoG=[10.0**v for v in lg]; g2=g1*(1+a); d=1+dd
    U=k+1; ec=1-(1/(2*U)+math.sqrt(1/(4*U*U)+k/d/U))
    return (g1,g2,g3,g2*k,g1/k*g3*d,1.0,KoG),ec
def fold(par,ec):
    T=lambda e:bool(roots(*coef(np.array([e]),*par)[:3])[0][0])
    if not T(0.0): return None
    lo,hi=0.0,ec
    for _ in range(60):
        m=(lo+hi)/2
        if T(m): lo=m
        else: hi=m
    return lo
