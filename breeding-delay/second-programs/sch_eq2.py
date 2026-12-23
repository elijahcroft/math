# second derivative of ln(a+sqrt(d^2+c w^2)) : formula against a difference quotient with 60 digits
from decimal import Decimal as D, getcontext
import random
getcontext().prec=60; random.seed(2); worst=D(0); n=0
f=lambda x,a,c,d:(a+(d*d+c*x*x).sqrt()).ln()
for _ in range(6000):
    d=D(repr(random.random() if random.random()<.6 else 10**random.uniform(-4,0))); 
    if not 0<d<1: continue
    a=1-d;c=1-2*d;w=D(repr(random.random()))*D('0.999')
    S=(d*d+c*w*w).sqrt(); q=c*(d*d*(a+2*S)-S**3)/(S**3*(a+S)**2); p=c*w/(S*(a+S)); h=D('1e-15')
    num=(f(w+h,a,c,d)-2*f(w,a,c,d)+f(w-h,a,c,d))/h**2; nu1=(f(w+h,a,c,d)-f(w-h,a,c,d))/(2*h)
    worst=max(worst,abs(num-q)/(1+abs(q)),abs(nu1-p)/(1+abs(p))); n+=1
print(n,'cases, largest relative difference',float(worst))
