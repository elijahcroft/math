# exact checks for Haviv-Ravner Conjecture 5.6
from fractions import Fraction as F
import random
def Wrec(a,b,r,W0): # formula (1)/(2) of the paper; tagged customer with rate a
    rho=sum(r);Wk=[]
    def w(a,upto):
        num=W0/(1-rho)-sum(r[k]*Wk[k]*(1-b[k]/a) for k in range(upto) if b[k]<a)
        den=1-sum(r[k]*(1-a/b[k]) for k in range(len(b)) if b[k]>a)
        return num/den
    for i in range(len(b)): Wk.append(w(b[i],i))
    return w(a,len(b)),Wk
def L(t,b,r): return 1-sum(r[k]*(1-t/b[k]) for k in range(len(b)) if b[k]>t)
def Wcl(a,b,r,W0): # (W0/a) int_0^a L^-2 ; L is linear between bids, so each piece is length/(L_left L_right)
    p=[F(0)]+[x for x in b if x<a]+[a];return W0/a*sum((y-x)/(L(x,b,r)*L(y,b,r)) for x,y in zip(p,p[1:]))
def E(a,b,r): # int_0^a 2 t L'/L^3 dt = int_0^a (L(t)^-2-L(a)^-2)dt
    p=[F(0)]+[x for x in b if x<a]+[a];return sum((y-x)/(L(x,b,r)*L(y,b,r)) for x,y in zip(p,p[1:]))-a/L(a,b,r)**2
random.seed(5)
for t in range(3000):
    n=random.randint(1,7);b=sorted({F(random.randint(1,400),random.randint(1,40)) for _ in range(n)});n=len(b)
    x=[random.choice([1,1,2,5,30,300]) for _ in range(n+1)];r=[F(v,sum(x)) for v in x[:n]];W0=F(random.randint(1,9),random.randint(1,9))
    for a in b+[F(random.randint(1,900),random.randint(1,40)) for _ in range(3)]:
        assert Wrec(a,b,r,W0)[0]==Wcl(a,b,r,W0)
        assert L(a,b,r)<=1 and E(a,b,r)>0
    # variables of the proof: eta=t L'(t-) = L-alpha-(loads of classes passed)
    al=1-sum(r)
    for i in range(n):
        s=sum(r[k]/b[k] for k in range(i,n));assert s*b[i]==L(b[i],b,r)-al-sum(r[:i])
    assert L(b[-1],b,r)==1
    # -W'(a)=W0 E(a)/a^2 : exact one-sided check by the slope of a rational function on one piece
print('closed form = recursion, eta identity, L(b_N)=1 : 3000 random systems, exact')
