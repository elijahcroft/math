# Own check of the two family theorems with the value of bold play enclosed from both sides (exact fractions).
from fractions import Fraction as F
import random
def V(f,r,a,w,depth):                      # lower and upper bound for the chance of bold play
    p=(1+a)/(1+r); lo=F(0); k=F(1)
    for _ in range(depth):
        if f>=1: return lo+k,lo+k
        if f<=0: return lo,lo
        if f<p: k*=w; f=f/p
        else: lo+=k*w; k*=1-w; f=(f/p-1)/r
    return lo,lo+k*min(F(1),f/(1+a)) if f<1 else lo+k
rnd=random.Random(8); n1=n2=0
while n1<150:
    r=F(rnd.randint(63,99),100); a=F(rnd.randint(1,99),100)*(r*r+r-1)
    if not 0<a<r: continue
    p=(1+a)/(1+r); d=1
    while p*(1+p**d)>=1: d+=1
    m=1
    while p*(1+r*p**m+r*p**(m+d))>=1: m+=1
    if m+d>14: continue
    w=1/(1+r); t1=p*(1+r*p**m); t2=p**(m+d+1); f=p*(t1+r*t2); s=p*(t1-t2)
    assert 0<s<f<1 and (f+r*s)/(1+a)==t1 and (f-s)/(1+a)==t2
    D=w*V(t1,r,a,w,60)[0]+(1-w)*V(t2,r,a,w,60)[0]; assert D>V(f,r,a,w,60)[1],(r,a); n1+=1
while n2<150:
    r=F(rnd.randint(101,500),100); a=F(rnd.randint(1,99),100)*(r-1)/2; p=(1+a)/(1+r); lo=1/(1+r*(1+a)); w=lo+(1/(1+r)-lo)*F(rnd.randint(1,10),10); m=1
    while p*(1+2*r*p**m)>=1: m+=1
    if m>12: continue
    t1=p*(1+r*p**m); t2=p**(m+1); f=p*(t1+r*t2); s=p*(t1-t2); assert 0<s<f<1 and (f+r*s)/(1+a)==t1 and (f-s)/(1+a)==t2
    D=w*V(t1,r,a,w,80)[0]+(1-w)*V(t2,r,a,w,80)[0]; assert D>V(f,r,a,w,80)[1],(r,a,w); n2+=1
print('theorem 1:',n1,'random fair cases, theorem 2:',n2,'random cases with w from just above the bound to fair; the other plan is better in all')
