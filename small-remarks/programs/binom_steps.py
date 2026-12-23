# numerical test of every step of binomial-share.md (floating point)
import random
from math import log,sqrt,exp,comb
rng=random.Random(4)
def solve(f,lo,hi):                      # f(lo)<0<f(hi) or reversed
    s=f(lo)<0
    for _ in range(200):
        m=(lo+hi)/2
        if (f(m)<0)==s: lo=m
        else: hi=m
    return (lo+hi)/2
w4=w3=1e9;d3=0;n=0
for _ in range(4000):
    c=rng.uniform(.01,.99);g=lambda x:c*log(x)+(1-c)*log(1-x)
    y=c*rng.uniform(.02,.95);s=g(y)
    G=lambda w:c*(__import__('math').log1p(-w))+(1-c)*log(w)
    W=lambda s:exp(solve(lambda v:G(exp(v))-s,-690.,log(1-c))); Z=lambda s:1-W(s)
    if G(exp(-690.))>s: continue
    Y=lambda s:solve(lambda x:g(x)-s,1e-300,c)
    w=W(s);z=1-w; n+=1
    M1=(z-y)/(__import__('math').log1p(-w)-log(y)); M2=(z-y)/(__import__('math').log1p(-y)-log(w))
    er=abs(c-M1/(M1+M2)); assert er<1e-7,(c,y,w,er)
    assert c>M1>sqrt(y*z) and M1+M2<1
    w4=min(w4,c/sqrt(y*z)-1)
    lr=lambda s:log(W(s)*(c-Y(s))/((Z(s)-c)*(1-Y(s))))
    der=(1-c)*(z/(z-c)**2-y/(c-y)**2); w3=min(w3,der*(c-y)**2)
    if .05<c<.95 and z<.999 and y>.01 and c-y>.02:
        h=1e-4*abs(s); num=(lr(s+h)-lr(s-h))/(2*h); d3=max(d3,abs(num-der)/abs(der))
print('step 3/4: cases',n,'smallest c/sqrt(yz)-1',w4,'smallest scaled slope',w3,'largest relative error of the derivative formula',d3)
def F(n,c,p,N=4000):                     # tanh-free midpoint rule in x=u^k to tame the end at 0
    k=max(1.,3/(c*n));A=B=0.
    for i in range(N):
        u=(i+.5)/N; x=p*u**k; A+=exp(n*(c*log(x)+(1-c)*log(1-x)))*k/u/N
        x=p+(1-p)*u; B+=exp(n*(c*log(x)+(1-c)*log(1-x)))/x*(1-p)/N
    return A/(A+B)
e=0
for a,m,t,p in ((1,2,3,.5),(2,3,4,.5),(3,4,2,.5),(3,5,3,.6),(1,4,5,.2),(1,3,2,1/3)):
    N=m*t;K=a*t; e=max(e,abs(F(N,a/m,p)-sum(comb(N,j)*p**j*(1-p)**(N-j) for j in range(K,N+1))))
print('step 1: largest difference between integral and binomial sum',e)
bad=0
for _ in range(60):
    c=rng.uniform(.05,.95);p=c*rng.choice([1,rng.uniform(.3,1)]);n1=rng.uniform(.5,30);n2=n1*rng.uniform(1.05,2)
    bad+=not F(n2,c,p)<F(n1,c,p)
print('real n: violations',bad,'of 60')
