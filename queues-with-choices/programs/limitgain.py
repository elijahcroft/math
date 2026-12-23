# light-load limit of (best unequal - best equal), one fast server, at e=f(k+1): max_x 1-x-P_k(x)
from math import lgamma, exp, log
def P(k,x): return exp((k-1)*log(1+x/k)+lgamma(k)+lgamma(1+x)-lgamma(k+x))
for k in (2,3,4,5,6,8,10,20,100,1000,10**6,10**12):
    b=max((1-x-P(k,x),x) for x in [i/2000 for i in range(0,2001)]); print(k,"H_k" ,round(sum(1/j for j in range(1,min(k,10**5)+1)),3),"max gain",round(b[0],5),"x",b[1])
