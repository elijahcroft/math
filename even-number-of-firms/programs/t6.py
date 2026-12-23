# induction step of the uniqueness theorem on random exact instances:
#  firms 1..k-1 single with x_i=b_i ; (S) firm k single, x_k<b_k, 2k<n+1  => right move gains
#                                    (P) pair (k,k+1) at b_k, 2k<n-1      => firm k+1 gains moving right
from core import *
import core, random
from t5 import slope, bounds
random.seed(5)
def build(n,k,g,kind):
    r=g/(1+g)
    L=[r**i for i in range(k-1)]; b=[F(0)]
    for l in L: b.append(b[-1]+l)
    x=b[1:]                       # x_i=b_i , i<k
    Lprev=L[-1] if L else None
    if kind=='S':
        # L_k with 0 <= g(L_{k-1}-L_k) < L_k  (x_k = b_{k-1}+g(L_{k-1}-L_k) < b_k)
        if Lprev is None: Lk=F(1); xk=F(random.randint(0,9),10)*Lk
        else:
            Lk=Lprev*F(random.randint(1,99),100)*F(1)/(1) ; 
            lo=Lprev*g/(g+1)                     # need Lk > lo
            Lk=lo+(Lprev-lo)*F(random.randint(1,20),20)
            xk=b[-1]+g*(Lprev-Lk)
            if not (xk>x[-1]): return None
        L.append(Lk); b.append(b[-1]+Lk); x.append(xk)
        if not xk<b[-1]: return None
    else:
        Lk=r*Lprev if Lprev is not None else F(1)       # x_k=b_k
        L+= [Lk,Lk]; b.append(b[-1]+Lk); x+= [b[-1],b[-1]]; b.append(b[-1]+Lk)
    while len(x)<n:
        i=len(x)                   # choose L_{i+1}, x_{i+1}
        for _ in range(50):
            xn=x[-1]+L[-1]*F(random.randint(1,30),10)
            Ln=L[-1]+(abs(b[-1]-x[-1])-abs(b[-1]-xn))/g
            if Ln>0: break
        else: return None
        L.append(Ln); x.append(xn); b.append(b[-1]+Ln)
    tot=b[-1]
    if x[-1]>tot: return None
    x=[v/tot for v in x]; L=[v/tot for v in L]
    if len(set(x))!=len(x)-(kind=='P'): return None
    if solve(x,g)!=L: return None
    return x
cS=cP=0
for _ in range(6000):
    n=random.randint(3,10); g=F(random.randint(1,400),random.randint(1,80)); kind=random.choice('SP')
    k=random.randint(1,n)
    if kind=='S' and not (2*k<n+1): continue
    if kind=='P' and not (2*k<n-1): continue
    x=build(n,k,g,kind)
    if x is None: continue
    if kind=='S':
        s=slope(x,k-1,1,g); assert s>0,(n,k,g,x); cS+=1
    else:
        s=slope(x,k,1,g); assert s>0,(n,k,g,x); cP+=1
print('induction steps ok: single',cS,'pair',cP)
