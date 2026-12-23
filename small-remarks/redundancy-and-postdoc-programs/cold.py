# exact test of Kuiti-Hazra-Finkelstein Theorem 2.2 (cold redundancy, component vs system level), m=1
from fractions import Fraction as F
from itertools import product
import random
def kth(v,k): return sorted(v,reverse=True)[k-1]   # life of k-out-of-n:G system = k-th largest life
def probs(X,Y,k):
    """X,Y lists of dicts value->prob. returns P(comp>sys),P(sys>comp),Ecomp,Esys"""
    n=len(X); a=b=F(0); ec=es=F(0)
    for xs in product(*[list(d.items()) for d in X]):
        px=F(1)
        for _,p in xs: px*=p
        xv=[v for v,_ in xs]
        for ys in product(*[list(d.items()) for d in Y]):
            p=px
            for _,q in ys: p*=q
            yv=[v for v,_ in ys]
            c=kth([s+t for s,t in zip(xv,yv)],k); s=kth(xv,k)+kth(yv,k)
            ec+=p*c; es+=p*s
            if c>s: a+=p
            elif s>c: b+=p
    return a,b,ec,es
if __name__=='__main__':
    h=F(1,2); coin={0:h,1:h}
    for n in (2,3,4):
        for k in range(1,n+1):
            print('fair 0/1 lives n',n,'k',k,'P(comp>sys),P(sys>comp),E:',*probs([coin]*n,[coin]*n,k))
    random.seed(1)
    for n in (3,4):
      for k in range(2,n):
        bad=0; N=300; best=None
        for _ in range(N):
            def rd():
                vals=random.sample(range(0,6),2); p=F(random.randint(1,9),10); return {vals[0]:p,vals[1]:1-p}
            X=[rd() for _ in range(n)]; Y=[rd() for _ in range(n)]
            r=probs(X,Y,k)
            if r[1]>r[0]:
                bad+=1
                if best is None or r[1]-r[0]>best[0]: best=(r[1]-r[0],X,Y,r)
        print('random n',n,'k',k,'violations',bad,'of',N,best and best[1:])
