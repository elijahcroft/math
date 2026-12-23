# Checks of the functions used in Theorem L (no gain) and Theorem U (gain) for the Brownian-bridge problem.
import math, numpy as np
from math import erfc, sqrt, pi, exp
def h(u):  # h(u)=int_0^inf exp(u*l-l^2/2) dl = sqrt(2pi) e^{u^2/2} Phi(u); stable via erfcx-like for negative u
    if u<-5:
        # Mills series
        x=-u; s=1/x-1/x**3+3/x**5-15/x**7+105/x**9; return s
    return sqrt(2*pi)*exp(u*u/2)*0.5*erfc(-u/sqrt(2))
# alpha: h(a)(1-a^2)=a
lo,hi=0.5,0.99
for _ in range(200):
    mid=(lo+hi)/2
    if h(mid)*(1-mid*mid)-mid>0: lo=mid
    else: hi=mid
al=(lo+hi)/2; kap=1-al*al
print('alpha',al,'kappa',kap,'h(alpha)',h(al),al/kap,'w0=kappa*h(0)',kap*h(0))
G=lambda z: kap*h(z)-z
G1=lambda z: kap*(z*h(z)+1)-1
G2=lambda z: kap*((1+z*z)*h(z)+z)
G3=lambda z: kap*(2*z*h(z)+(1+z*z)*(z*h(z)+1)+1)
print('G(al),G1(al),G2(al) (should be 0,0,2al)',G(al),G1(al),G2(al),2*al,'G3(al)',G3(al),'G2(0)',G2(0))
# min of G over a grid: should be >=0
zs=np.linspace(-30,6,360001)
print('min G on grid',min(G(z) for z in zs[::50]))
# Theorem L check: Phi<=phi' on domain B>=-b(1+s), s>=0. In scaled form rho=sqrt(1+s), z=B/rho:
# R(rho,z)=a1*rho*exp(-2b z rho-2b^2 rho^2) - a2*rho*exp(2 b z rho-2 b^2 rho^2) - a3*rho <= G(z) for z>=-b*rho
def checkL(b,eps,verbose=False):
    u=al-eps
    E=-G1(u)/(4*b*math.cosh(2*b*eps))
    a3=2*E*math.sinh(2*b*eps)-G(u)
    a1=E*exp(2*b*b+2*b*al); a2=a1*exp(-4*b*al)
    worst=1e9
    for rho in list(np.linspace(1,1.2,81))+list(np.linspace(1.2,6,97)):
        z=np.linspace(-b*rho,8,40001)
        R=a1*rho*np.exp(-2*b*z*rho-2*b*b*rho*rho)-a2*rho*np.exp(np.minimum(2*b*z*rho-2*b*b*rho*rho,700))-a3*rho
        Gz=np.array([G(x) for x in z[::40]]); 
        d=(Gz-R[::40]).min(); worst=min(worst,d)
    # fine check near tangency at rho=1
    z=np.linspace(u-0.2,al+0.2,400001)
    R=a1*np.exp(-2*b*z-2*b*b)-a2*np.exp(2*b*z-2*b*b)-a3
    Gz=kap*np.sqrt(2*pi)*np.exp(z*z/2)*0.5*(1+np.vectorize(math.erf)(z/sqrt(2)))-z
    d2=(Gz-R).min()
    return a1,a3,worst,d2
for b in [1.25,1.3,1.5,2.0,2.5,3.0]:
    em=(2*b*b/al)*exp(-2*b*b-2*al*b)
    for f in [1.0,0.5,0.01]:
        a1,a3,w,d2=checkL(b,em*f)
        print('b',b,'eps',em*f,'a1/b',a1/b,'a3',a3,'min(G-R) coarse',w,'fine near tangency',d2)
