from hopf_rigor import *
from fractions import Fraction as Fr
import numpy as np, math
def icos(x):  # x interval inside a monotone or general range, small width
    lo,hi=x.a,x.b; vals=[cos(lo),cos(hi)]; m,M=min(vals),max(vals); k=math.floor(lo/pi)
    for j in (k,k+1,k+2):
        if lo-1e-9<=j*pi<=hi+1e-9:
            if j%2==0: M=1.0
            else: m=-1.0
    return I(max(-1.0,m-1e-14),min(1.0,M+1e-14))
def isin(x): return icos(x-I(dn(pi/2),up(pi/2)))
def P(w,e,mu):     # Re, Im of p(i w,tau)=A(iw)L+B(iw)
    g1,g2,g3,M,y,X,sg,F,c2,c1,c0=quantities(e,mu)
    t=I(dn(-log1p(-e.a)*(1-1e-14)),up(-log1p(-e.b)*(1+1e-14)))/I(mu); ph=w*t; c,s=icos(ph),isin(ph)   # L=c-i s
    a2=-(M*(X+y)); a1=F-X*M*(g1+g2)-g2*(g1+y)-g3*M*y; a0=g1*F-X*M*g1*g2-g3*g2*(g1+y)
    Ar=a0-a2*w.sq(); Ai=a1*w; q0=X*g1+g3*(g1+y); q1=g1+y+g3+X
    qr=q0-w.sq(); qi=q1*w; Br=g2*qr-w*qi; Bi=g2*qi+w*qr
    return Ar*c+Ai*s+Br, Ai*c-Ar*s+Bi, t
mid=lambda i:(i.a+i.b)/2
def newton(w,e,mu):
    f=lambda w,e:np.array([mid(v) for v in P(I(w),I(e),mu)[:2]])
    for _ in range(40):
        v=f(w,e); hw,he=1e-6*w,1e-6*e; J=np.array([(f(w+hw,e)-f(w-hw,e))/(2*hw),(f(w,e+he)-f(w,e-he))/(2*he)]).T; d=np.linalg.solve(J,v); w-=d[0]; e-=d[1]
    return w,e,np.linalg.inv(J)
def miranda(w,e,Y,mu,rw,re,n=16):
    def h(iw,ie):
        a,b,_=P(iw,ie,mu); return Fl(Y[0,0])*a+Fl(Y[0,1])*b, Fl(Y[1,0])*a+Fl(Y[1,1])*b
    Fl=lambda x:I(float(x)); part=lambda c,r:[I(c-r+2*r*k/n,c-r+2*r*(k+1)/n) for k in range(n)]
    ok=all(h(I(w+rw),q)[0].a>0 and h(I(w-rw),q)[0].b<0 for q in part(e,re)) and all(h(q,I(e+re))[1].a>0 and h(q,I(e-re))[1].b<0 for q in part(w,rw))
    return ok
if __name__=="__main__":
    mu=Fr(1,1000)
    from hopf_full import *
    al_,K_,G_,B_,k_,b_,x_=0.04,150,375,0.015,1e4,1e-5,0.17
    p=gparams(al_,K_,B_*G_/k_,K_/(G_*k_),b_,x_,1e-3)
    for tau0 in (32.63042,37.84162):
        e0=1-math.exp(-1e-3*tau0); two,w1,w2,tau,F=branch(np.array([e0]),p,1e-3); j=int(abs(F[1][0]-round(F[1][0]))<abs(F[0][0]-round(F[0][0]))); w0=(w1,w2)[j][0]
        w,e,Y=newton(w0,e0,mu); ok=[miranda(w,e,Y,mu,1e-6*w,1e-6*e,n) for n in (100,1000,4000)]; t=P(I(w-1e-6*w,w+1e-6*w),I(e-1e-6*e,e+1e-6*e),mu)[2]
        print('zero proven in box:',ok,'branch',j+1,'omega=%.8f'%w,'M=%.8f'%(1-e),'tau in [%.5f,%.5f]'%(t.a,t.b),'omega*tau=%.5f <2pi'%(w*t.b))
    # exact Case II at mu=0, M=1 (rational arithmetic): exhibits z with phi(z)<0
    for mu in (Fr(0),Fr(1,10000),Fr(1,1000)):
        g1,g2,g3=xi+mu,al+xi+mu,be+mu; y=g1*g2/aK; s=KoG*y/g2; X=(BG-y*g3)/(y*s*g3); sg=s*X/(1+s*X); F=g2*sg*g3
        q0=X*g1+g3*(g1+y); Qb=(g1+y)**2+g3*g3+X*X+2*X*(y+g3); c2=g2*g2+g1*g1+2*g1*y+g3*g3+2*X*g3
        a2=-(X+y); a1=F-X*(g1+g2)-g2*(g1+y)-g3*y; a0=g1*F-X*g1*g2-g3*g2*(g1+y); c1=g2*g2*Qb+q0*q0-a1*a1+2*a0*a2; s0=g1*F; c0=s0*(2*g2*q0-s0)
        z=-c1/(2*c2) if c1<0 else None; v=((z+c2)*z+c1)*z+c0; print('mu',mu,'M=1: X=%.6g'%float(X),'exact phi(z)<0:',v<0,'z=%.4g'%float(z),'phi=%.4g'%float(v),'c0=%.4g'%float(c0))
