# exact test:  U_A D_B - U_B D_A = (al-be) * K,  K>0,  at vertices of the parameter polygon + random interior points
from fractions import Fraction as F
import random
def UD(s,n,P,Q,al,be,i,j):
    U=(s-i)*(P*i+be*j)+(n-j)*(Q*j+al*i)
    D=i*(P*(s-i)+be*(n-j))+j*(Q*(n-j)+al*(s-i))
    return U,D
def K(s,n,P,Q,al,be,i,l):   # B=(i,l), A=(i+1,l-1)
    UB,_=UD(s,n,P,Q,al,be,i,l); j=l-1
    E=i*(al+be-2*P)-j*(al+be-2*Q)
    return (s+n)*UB-E*(i*n-l*s)
random.seed(2)
mn=None; cnt=0
def params(s,n):
    # polygon 0<=be<=al, al<=1/n, be<=1/s (s=1 forces al=1/n, n=1 forces be=1/s)
    V=[(F(0),F(0)),(F(1,n),F(0)),(F(1,n),min(F(1,n),F(1,s)))]
    if s>n: V.append((F(1,s),F(1,s)))
    if s==1: V=[v for v in V if v[0]==F(1,n)]
    if n==1: V=[v for v in V if v[1]==F(1,s)]
    R=[]
    for _ in range(2):
        w=[F(random.randint(1,50)) for _ in V]; t=sum(w)
        R.append((sum(a*v[0] for a,v in zip(w,V))/t,sum(a*v[1] for a,v in zip(w,V))/t))
    return V,R
zeros=set(); neg=[]
for s in range(1,15):
    for n in range(1,15):
        V,R=params(s,n)
        for kind,L in(('v',V),('r',R)):
            for al,be in L:
                P=(1-n*al)/(s-1) if s>1 else F(0); Q=(1-s*be)/(n-1) if n>1 else F(0)
                for i in range(s):
                    for l in range(1,n+1):
                        k=K(s,n,P,Q,al,be,i,l); cnt+=1
                        UA,DA=UD(s,n,P,Q,al,be,i+1,l-1); UB,DB=UD(s,n,P,Q,al,be,i,l)
                        assert UA*DB-UB*DA==(al-be)*k
                        if k<0: neg.append((kind,s,n,al,be,i,l,k))
                        if k==0: zeros.add((kind,s,n,str(al),str(be),i,l))
print(cnt,'neg',len(neg),neg[:5],'zeros',len(zeros),sorted(zeros)[:8])
