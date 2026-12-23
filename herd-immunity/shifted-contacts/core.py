# T integer-valued in units; e^{-T*unit}=rho (Fraction). law: list of (t,prob). rates: integers (multiples)
from fractions import Fraction as F
from math import comb
class M:
    def __init__(s,rho,law):
        s.rho=F(rho); s.law=[(t,F(p)) for t,p in law]; s.c={}
        assert sum(p for t,p in s.law)==1
    def phi(s,th):      # E e^{-th T}
        if th not in s.c: s.c[th]=(sum(p*s.rho**(t*th) for t,p in s.law), sum(p*t*s.rho**(t*th) for t,p in s.law))
        return s.c[th]
def afun(m,lam,N):
    """a_y, y=1..N : P(all of G_y reach 1) at rate lam"""
    a={}
    for k in range(1,N+1):
        a[k]=1-sum(comb(k-1,x-1)*a[x]*m.phi(lam*x)[0]**(k-x) for x in range(1,k))
    return a
def Afun(m,lam,gam,y,N):
    A=[]
    for k in range(N+1):
        A.append(m.phi(lam*y)[0]**k-sum(comb(k,j)*A[j]*m.phi(gam*(y+j))[0]**(k-j) for j in range(k)))
    return A
def ftab(m,gam,pi,n):
    """f_j(k*gam) and -derivative, j+k<=n : dict"""
    f={};d={}
    for j in range(n+1):
        for k in range(n-j,-1,-1):
            p,q=m.phi(k*gam); 
            # sum_i C(j,i) f_i(k+j-i) (pi p)^{j-i} = p^j ; derivative (minus d/dtheta)
            v=p**j; w=(j*p**(j-1)*q if j else F(0))
            for i in range(j):
                e=j-i
                v-=comb(j,i)*f[i,k+e]*(pi*p)**e
                w-=comb(j,i)*(d[i,k+e]*(pi*p)**e+f[i,k+e]*e*pi**e*p**(e-1)*q)
            f[j,k]=v; d[j,k]=w
    return f,d
