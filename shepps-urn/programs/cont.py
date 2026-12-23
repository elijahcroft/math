# Continuous problem in the coordinates z=X/sqrt(1-t), B=b/sqrt(1-t) (floor at z=-B). Deficiency D=F-w >=0 solves
#   (1/2)D_zz-(z/2)D_z+(B/2)D_B-(1/2)D=0 in the continuation region, obstacle D<=q=F-z, D=q(-B) on z=-B.
# Marching in B downwards from a large B (there D~0). Grid y in[0,1] stretched so that points cluster near z=alpha. Implicit Euler/BDF2 + Brennan-Schwartz.
import numpy as np, math, sys
from math import erfc, exp, sqrt, pi, log
def h(z): # int_0^inf e^{lz-l^2/2}dl
    return sqrt(pi/2)*exp(z*z/2)*erfc(-z/sqrt(2)) if z>-20 else (1/-z)*(1-1/z**2+3/z**4)
lo,hi=0.5,1.0
for _ in range(100):
    mid=(lo+hi)/2
    if (1-mid*mid)*h(mid)>mid: lo=mid
    else: hi=mid
al=(lo+hi)/2; print('alpha',al)
F=lambda z:(1-al*al)*h(z); dF=lambda z:z*F(z)+1-al*al; q=lambda z:F(z)-z; dq=lambda z:dF(z)-1
print('F(0)',F(0),"q''(alpha)/(2alpha)",(F(al)+al*dF(al))/(2*al))
def solve(J,dl,B1=3.2,B0=0.4):
    # z = al - (B+al)*phi(y), phi(y)=(e^{cy}-1)/(e^c-1), clusters at z=al (y=0)
    c=9.0; y=np.linspace(0,1,J+1); phi=np.expm1(c*y)/math.expm1(c); 
    qv=np.vectorize(q)
    lB=log(B1); D=None; out=[]
    z=al-(B1+al)*phi
    # start: D from hitting probability of the bridge times loss, crude (it is tiny at B1)
    D=np.minimum(q(-B1)*np.exp(-2*B1*(B1+z)),qv(z)); D[0]=0
    n=int(round((lB-log(B0))/dl)); dphi=phi[1:]-phi[:-1]
    for it in range(1,n+1):
        lB2=lB-dl; B=exp(lB2); L=B+al; z=al-L*phi; Q=qv(z)
        # D_{lnB}|_z = D_{lnB}|_y - D_z * z_{lnB}|_y,  z_{lnB}|_y=-B*phi ; equation: (1/2)D_{lnB}|_z = -(1/2)D_zz+(z/2)D_z+(1/2)D
        # => D_{lnB}|_y = -D_zz+z D_z + D - B phi D_z ;  step down in lnB: D_old=D_new+dl*( ... ) -> D_new - dl*(D_zz-(z-B phi)D_z - D)=D_old
        hz=-L*dphi # z[i+1]-z[i]<0
        hm=hz[:-1]; hp=hz[1:]
        a2m=2/(hm*(hm+hp)); a2p=2/(hp*(hm+hp)); a2c=-(a2m+a2p)
        a1m=-hp/(hm*(hm+hp)); a1p=hm/(hp*(hm+hp)); a1c=(hp-hm)/(hm*hp)
        dr=-(z-B*phi)[1:-1]
        A=-dl*(a2m+dr*a1m); Cc=-dl*(a2p+dr*a1p); Bb=1-dl*(a2c+dr*a1c-1)
        # unknowns i=1..J-1 ; D[J]=q(-B); obstacle active near y=0 : eliminate from floor side (i=J-1 down to 1), then substitute from i=1 up
        rhs=D[1:-1].copy(); DJ=Q[J]; 
        cp=np.empty(J-1); dp=np.empty(J-1)
        # row i: A_i D_{i-1}+B_i D_i + C_i D_{i+1}=rhs ; express D_i = dp_i - cp_i D_{i-1}
        e_c=0.0; e_d=DJ
        Al=A.tolist();Bl=Bb.tolist();Cl=Cc.tolist();rl=rhs.tolist()
        for i in range(J-2,-1,-1):
            m=Bl[i]-Cl[i]*e_c; e_d=(rl[i]-Cl[i]*e_d)/m; e_c=Al[i]/m; cp[i]=e_c; dp[i]=e_d
        Dn=np.empty(J+1); Dn[0]=0; Dn[J]=DJ; prev=0.0; act=0
        cl=cp.tolist(); dd=dp.tolist(); Ql=Q.tolist(); 
        for i in range(J-1):
            val=dd[i]-cl[i]*prev
            if val>Ql[i+1]: val=Ql[i+1]; act=i+1
            Dn[i+1]=val; prev=val
        # locate boundary by linear extrapolation of sqrt(q-D)... use D_z: at the boundary D=q ; refine using sqrt(q-D)
        g=np.sqrt(np.maximum(Q[act+1:act+4]-Dn[act+1:act+4],0)); zz=z[act+1:act+4]
        zb=zz[0]-g[0]*(zz[1]-zz[0])/(g[1]-g[0]) if g[1]>g[0] else z[act]
        out.append((B,al-zb,al-z[act],al-z[act+1]))
        D=Dn; lB=lB2
    return np.array(out)
if __name__=='__main__':
    J=int(sys.argv[1]); dl=float(sys.argv[2])
    o=solve(J,dl); np.save('cont_%d.npy'%J,o)
    from bisect import bisect
    print('   B     delta(solver)  [grid cell]            delta_U(play above)  delta_L(stop below)  ratio to (2B^2/al)e^{-2B(B+al)}')
    for B in [2.5,2.2,2.0,1.8,1.6,1.5,1.4,1.2,1.0,0.8,0.6]:
        i=np.argmin(abs(o[:,0]-B)); b,de,l,hh=o[i]
        # play if |q'(u)|*(...) > (b+F(-b))(4b+u)/... ; smallest delta=al-u with this
        def play(dl_): u=al-dl_; return -dq(u)*(exp(2*b*(b+u))-exp(-(2*b+u)*(b+u)))>(b+F(-b))*(4*b+u)
        def stop(dl_): u=al-dl_; return (-dq(u)/(2*b)+q(u))*exp(2*b*(b+u))<=2*b
        a_,c_=0,al
        for _ in range(80):
            m=(a_+c_)/2
            if play(m): c_=m
            else: a_=m
        dU=c_; a_,c_=0,al
        for _ in range(80):
            m=(a_+c_)/2
            if stop(m): a_=m
            else: c_=m
        dL=a_
        print('%.4f  %.5e  [%.4e,%.4e]  %.5e  %.5e  %.4f'%(b,de,l,hh,dU,dL,de/((2*b*b/al)*exp(-2*b*(b+al)))))
