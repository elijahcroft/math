# Own check of "equilibrium exactly for an even number of shops" (exact fractions; written separately from the finder's programs)
# shares: L_i > 0, sum 1, g (L_{i+1}-L_i) = |b_i-x_i| - |b_i-x_{i+1}|, b_i = L_1+..+L_i.  Solved by shooting on L_1.
from fractions import Fraction as F
import random, sys
def shoot(xs,g,a):                       # returns b_n - 1, its slope in a, loads
    L=a; dL=F(1); b=a; db=F(1); out=[L]
    for i in range(len(xs)-1):
        p,q=xs[i],xs[i+1]; phi=abs(b-p)-abs(b-q); c=2 if p<=b<q else 0
        L+=phi/g; dL+=F(c)*db/g; b+=L; db+=dL; out.append(L)
    return b-1,db,out
def shares(xs,g):
    lo,hi=F(-3),F(3)
    while shoot(xs,g,lo)[0]>0: lo*=4
    while shoot(xs,g,hi)[0]<0: hi*=4
    a=F(1,len(xs))
    while True:
        v,s,L=shoot(xs,g,a)
        if v==0: return L
        if v<0: lo=a
        else: hi=a
        t=a-v/s
        a=t if lo<t<hi else (lo+hi)/2
        if a.denominator>10**400: raise SystemExit('stuck')
def share_of(rest,y,g):
    ys=sorted(rest+[y]); return shares(ys,g)[ys.index(y)]
def cand(n,g):
    m=n//2; r=F(g)/(1+g); w=[r**i for i in range(m)]; s=2*sum(w); X=[]; t=F(0)
    for v in w: t+=v/s; X.append(t)
    return X+[1-v for v in reversed(X)]
def best(n,g,grid):
    xs=cand(n,g); L=shares(xs,g); m=n//2; w=(F(-9),None,None)
    for k in range(m):
        rest=xs[:k]+xs[k+1:]
        pts=set(F(t,grid) for t in range(grid+1))|set(xs)
        for x in xs:
            for e in (F(1,10**3),F(1,10**6)):
                pts|={max(F(0),x-e),min(F(1),x+e)}
        for y in pts:
            if y==xs[k]: continue
            d=share_of(rest,y,g)-L[k]
            if d>w[0]: w=(d,k+1,y)
    return w
def verify_def(xs,g,L):                  # definition: everybody in interval i has shop i among the cheapest
    b=[F(0)]
    for v in L: b.append(b[-1]+v)
    if b[-1]!=1 or min(L)<=0: return False
    for i in range(len(xs)):
        for z in (b[i],(b[i]+b[i+1])/2,b[i+1]):
            c=[abs(z-x)+g*l for x,l in zip(xs,L)]
            if c[i]!=min(c): return False
    return True
if __name__=='__main__':
    rnd=random.Random(5); bad=0
    for _ in range(1500):
        n=rnd.randint(2,8); g=F(rnd.randint(1,60),rnd.randint(1,12)); D=rnd.choice([3,6,20,97]); xs=sorted(F(rnd.randint(0,D),D) for _ in range(n))
        bad+=not verify_def(xs,g,shares(xs,g))
    print('shares against the definition, 1500 random cases, failures:',bad)
    print('candidate at g = 6 n^4: largest gain found (must be <= 0)')
    for n in (2,4,6,8,10): w=best(n,F(6*n**4),40); print('  n',n,float(w[0]),'shop',w[1],'to',float(w[2]))
    print('n = 4 around 4+2 sqrt 5 = 8.47214')
    for g in (F(847,100),F(848,100),F(849,100)): w=best(4,g,400); print('  g',float(g),float(w[0]),w[1],float(w[2]))
    print('n = 6 around 29.8873')
    for g in (F(29),F(298,10),F(30)): w=best(6,g,400); print('  g',float(g),float(w[0]),w[1],float(w[2]))
    # odd n: every configuration on random and structured places must have an improving move. Structured: shops at the inner ends of their own intervals
    print('odd n: does some shop always gain? structured places')
    for n in (3,5,7):
        for g in (F(1,3),F(2),F(15),F(300),F(20000)):
            res=[]
            for fam in 'ab':
                q=(n+1)//2
                # fixed point: put shops at interval ends, solve by iteration in floating point then rationalise
                xs=[(i+.5)/n for i in range(n)]
                for _ in range(4000):
                    L=[float(v) for v in shares([F(x).limit_denominator(10**9) for x in xs],g)] if _<60 else L
                    b=[0]
                    for v in L: b.append(b[-1]+v)
                    new=[b[i+1] if i<q-1 else (b[i] if i>q-1 else (b[i]+b[i+1])/2) for i in range(n)]
                    if fam=='b': new[q-1]=b[q]
                    if _>=60: break
                    xs=[.5*u+.5*v for u,v in zip(xs,new)]
                X=[F(x).limit_denominator(10**9) for x in xs]; L=shares(X,g); top=F(-9)
                for k in range(n):
                    rest=X[:k]+X[k+1:]
                    for y in [X[k]+s*F(1,e) for s in (1,-1) for e in (10**2,10**3,10**4)]+[F(t,30) for t in range(31)]:
                        if 0<=y<=1: top=max(top,share_of(rest,y,g)-L[k])
                res.append(float(top))
            print('  n',n,'g',float(g),'gain, single middle shop %.2e, paired middle shop %.2e'%tuple(res),'' if min(res)>0 else '  <<< NO GAIN FOUND')
