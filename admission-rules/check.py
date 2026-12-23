# Own check of the admission-control counterexamples, exact fractions, written from the model descriptions only.
from fractions import Fraction as F
from itertools import product
def solve(A,b):
    n=len(A); M=[r[:]+[b[i]] for i,r in enumerate(A)]
    for c in range(n):
        p=next(r for r in range(c,n) if M[r][c]!=0); M[c],M[p]=M[p],M[c]
        iv=1/M[c][c]; M[c]=[v*iv for v in M[c]]
        for r in range(n):
            if r!=c and M[r][c]!=0:
                f=M[r][c]; M[r]=[x-f*y if y else x for x,y in zip(M[r],M[c])]
    return [M[i][n] for i in range(n)]
def optimise(states,events,alpha):
    # events(s) -> list of (rate, [ (reward,next state), ... options ]) ; alpha>0 discounted, alpha=0 average (V(first)=0, gain g)
    ix={s:i for i,s in enumerate(states)}; E={s:events(s) for s in states}; pol={s:[0]*len(E[s]) for s in states}
    while True:
        n=len(states); m=n+(alpha==0); A=[[F(0)]*m for _ in range(m)]; b=[F(0)]*m
        for s in states:
            i=ix[s]; A[i][i]+=alpha
            if alpha==0: A[i][n]=F(1)
            for (rate,opt),k in zip(E[s],pol[s]):
                rew,t=opt[k]; A[i][i]+=rate; A[i][ix[t]]-=rate; b[i]+=rate*rew
        if alpha==0: A[n][0]=F(1)
        V=solve(A,b); ch=False
        for s in states:
            for j,(rate,opt) in enumerate(E[s]):
                vals=[r+V[ix[t]] for r,t in opt]; best=max(range(len(opt)),key=lambda k:vals[k])
                if vals[best]>vals[pol[s][j]]: pol[s][j]=best; ch=True
        if not ch: return {s:V[ix[s]] for s in states},(V[n] if alpha==0 else None)
def plus(s,i,d): t=list(s); t[i]+=d; return tuple(t)
# 1. loss system with 3 servers and three classes
def loss(C,lam,mu,R,alpha):
    k=len(lam); S=[s for s in product(range(C+1),repeat=k) if sum(s)<=C]
    def ev(s):
        e=[(F(mu[i]*s[i]),[(F(0),plus(s,i,-1))]) for i in range(k) if s[i]]
        if sum(s)<C: e+=[(F(lam[i]),[(F(0),s),(F(R[i]),plus(s,i,1))]) for i in range(k)]
        return e
    V,g=optimise(S,ev,alpha); return lambda s,i: R[i]+V[plus(s,i,1)]-V[s]
for al in (F(0),F(1,100),F(1)):
    G=loss(3,[2,200,1],[F(50),F(20),F(1,2)],[1,5,5000],al)
    print('three classes, discount',al,[ (s,str(G(s,0)) if al==0 else float(G(s,0)), 'accept' if G(s,0)>0 else 'refuse') for s in ((0,0,0),(0,0,1),(0,0,2))])
for al in (F(0),F(1,100),F(1)):
    G=loss(1,[10,10],[F(1),F(20)],[2,1],al); print('one server, reward 2 v 1, discount',al,'class 1 worth',G((0,0),0),'class 2 worth',G((0,0),1))
# 2./3. parallel upstream stations and one target station
def ku(lam,mu,P,srv,r,R,alpha):
    n=len(P); S=list(product(*[range(c+1) for c in srv])); Y=n
    def ev(s):
        e=[]
        for i in range(n):
            if s[i]<srv[i]: e.append((F(lam[i]),[(F(0),s),(F(r[i]),plus(s,i,1))]))
            if s[i]:
                t=plus(s,i,-1); e.append((mu[i]*s[i]*P[i],[(F(0),t)])) if P[i] else None
                o=[(F(0),t)]+([(F(R[i]),plus(t,Y,1))] if s[Y]<srv[Y] else []); e.append((mu[i]*s[i]*(1-P[i]),o))
        if s[Y]<srv[Y]: e.append((F(lam[Y]),[(F(0),s),(F(r[Y]),plus(s,Y,1))]))
        if s[Y]: e.append((F(mu[Y]*s[Y]),[(F(0),plus(s,Y,-1))]))
        return e
    V,g=optimise(S,ev,alpha)
    def T(i,x): # number of target places type i may see and still be let in; x = customers at the stations, the leaving one included
        x=list(x); x[i]-=1; t=0
        while t<srv[Y] and R[i]+V[tuple(x)+(t+1,)]-V[tuple(x)+(t,)]>0: t+=1
        return t
    return T
f=F
T=ku([1]*4,[f(100),f(2),f(10),f(1)],[f(9,10),f(9,10),f(0)],[1,1,1,2],[1,1,1,1],[50,10,9],f(1)); print('Ku-Jordan A thresholds',[T(i,(1,1,1)) for i in range(3)])
T=ku([2,5,2,10],[f(100),f(2),f(100),f(5)],[f(9,10),f(1,2),f(0)],[1,1,1,1],[1,1,1,1],[50,10,9],f(0)); print('Ku-Jordan B thresholds',[T(i,(1,1,1)) for i in range(3)])
for q in (2,9):
    T=ku([1]*3,[f(1)]*3,[f(0),f(0)],[1,1,1],[1,1,1],[10,q],f(1)); print('own revenue',q,'T2 =',T(1,(1,1)))
for q in (0,7):
    T=ku([1,1,20],[f(10),f(1),f(2)],[f(1,2),f(0)],[1,1,1],[1,1,q],[17,8],f(1)); print('new-customer revenue',q,'T2 =',T(1,(1,1)))
# discounted case once more with rewards paid when service ends (the paper's convention): reward R_i d_i/(d_i+alpha) at entry
al=F(1,100); d=[F(50),F(20),F(1,2)]; G=loss(3,[2,200,1],d,[r*x/(x+al) for r,x in zip((1,5,5000),d)],al)
print('rewards at the end of service, discount 1/100',[(s,round(float(G(s,0)),4)) for s in ((0,0,0),(0,0,1))])
