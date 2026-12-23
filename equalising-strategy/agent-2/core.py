# a_n = n*mu_n from phi(1..N) ; works with Fraction or mpmath
from fractions import Fraction
from math import comb
def a_seq(phi, N, one=Fraction(1)):
    # phi[k] for k=0..N ; returns a[0..N], g[1..N]
    g=[None]*(N+1); a=[0*one]*(N+1)
    for n in range(1,N+1):
        s=0*one
        for k in range(1,n):
            s+=k*comb(n,k)*g[k]*phi[k]**(n-k)
        g[n]=one-s/n
        a[n]=sum(k*k*comb(n,k)*g[k]*phi[k]**(n-k) for k in range(1,n+1))
    return a,g
def deltas(a):
    return [a[n+1]-2*a[n]+a[n-1] for n in range(1,len(a)-1)]
def phi_from_law(ws, xs, N):
    # x = 1-p = escape prob per contact ; phi(k)=sum w x^k
    return [sum(w*x**k for w,x in zip(ws,xs)) for k in range(N+1)]
