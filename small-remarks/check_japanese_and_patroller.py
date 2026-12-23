# own checks of four small results from Japanese journals, and of the patroller example (exact fractions unless said)
import random,time
from fractions import Fraction as F
from itertools import combinations,product
from math import cos,pi,comb
rnd=random.Random(31)
# 1. comparison designs: x is compared with x+-i, x+-j mod n; V = mean of 1/(4-2cos-2cos); strength as in the paper
def V(n,j): return sum(1/(4-2*cos(2*pi*k/n)-2*cos(2*pi*k*j/n)) for k in range(1,n))/n
def strength(n,j):
    r=0
    while True:
        r+=1; seen=set()
        for a in range(0,r+1):
            for b in range(-(r-a),r-a+1):
                if (a,b)==(0,0) or (a==0 and b<0): continue
                t=(a+b*j)%n; t=min(t,n-t)
                if t==0 or t in seen: return r-1
                seen.add(t)
for n in (39,42,47,61):
    L=sorted((V(n,j)**.5,j,strength(n,j)) for j in range(2,(n+1)//2)); s=max(x[2] for x in L); b=next(x for x in L if x[2]==s)
    print("1. n",n,"best Q1+Q%d error %.6f strength %d | best of the greatest strength: Q1+Q%d error %.6f strength %d"%(L[0][1],L[0][0],L[0][2],b[1],b[0],b[2]))
# 2. two cables: long covers k cells in a row, short covers one of N cells
ok=0; hi=0
for k in range(2,8):
    for N in range(k+2,5*k+4):
        P=[frozenset(range(s,s+k))|{e} for s in range(N-k+1) for e in range(N) if not s<=e<s+k]; q,h=divmod(N,k)
        if N>=2*k+1 and h:
            pairs=[(a,b) for a in range(N) for b in range(a+1,N) if (b-a)%k==0]; S=len(pairs); K=k*(q-1)+2*h; assert 2*S==q*K
            for A in P:
                c=[x for x in pairs if x[0] in A and x[1] in A]; assert len(c)==1
                for r in range(h): assert sum(1 for x in A if x%k==r)+sum(1 for x in c if x[0]%k!=r)<=2
            cov=[F(0)]*N
            if h<=q:
                v=F(k+1,N); assert h*v<=1
                for b in range(q):
                    for x in range(k): cov[b*k+x]+=F(1,q)
                    for d in range(q):
                        if d!=b:
                            for x in range(k): cov[d*k+x]+=F(1,q)*(1-h*v)/(k*(q-1))
                for x in range(q*k,N): cov[x]+=v
            else:
                v=F(h+1,h*(q+1))
                for m in range(q+1):
                    st=[b*k+(h if b>=m else 0) for b in range(q)]
                    for s in st:
                        for x in range(k): cov[s+x]+=F(1,(q+1)*q)
                    for x in range(h): cov[m*k+x]+=F(1,(q+1)*h)
            assert min(cov)>=v and v>F(1,q+1)+F(1,K),(k,N); ok+=1
        elif N<=2*k:
            g=N-k; strat=[(F(1,2*g),frozenset(range(k))|{e}) for e in range(k,N)]+[(F(1,2*g),frozenset(range(g,N))|{e}) for e in range(g)]
            for r,val in ((1,F(1,2)+F(1,2*g)),(2,F(1,g)),(3,F(1,2*g))):
                assert min(sum(p for p,A in strat if A>=set(c)) for c in combinations(range(N),r))==val,(k,N,r)
            U1=list(range(g))+list(range(k,N)); assert max(sum(x in A for x in U1) for A in P)<=g+1 and len(set(U1))==2*g
            assert max(sum(j in A and j+k in A for j in range(g)) for A in P)<=1
            T=[(s,s+1,s+k+1) for s in range(g-1)]+[(j,j+k,j+k+1) for j in range(g-1)]+[(g-1,N-2,N-1),(0,1,k)]
            assert len(T)==2*g and max(sum(set(t)<=A for t in T) for A in P)<=1,(k,N); hi+=1
print("2. two cables: no common strategy, all proof steps in",ok,"cases; common strategy with matching bounds in",hi,"cases")
# 3. ammunition with replenishment: z_t(i)=max(b v(i), b v(i+m)-a), u(i,w)=max(z(i), p u(i-1,w)+q w+(1-p) z(i-1))
def model(q,r,m,a,b,W,T,I,cost=None):
    p=(1-q)*(1-r); size=I+(T+1)*m+2; z=[F(0)]*size; phis=[]; hs=[]
    for t in range(T+1):
        n=len(z); v=[F(0)]*n; ga=[]
        for w,pr in W:
            u=[z[0]]; 
            for i in range(1,n): u.append(max(z[i],p*u[-1]+q*w+(1-p)*z[i-1]))
            for i in range(n): v[i]+=pr*u[i]
        # threshold h(i): least w where shooting is as good as waiting (piecewise linear and increasing in w): exact by bisection on pieces
        h=[None]
        for i in range(1,min(n,I+1)):
            def gain(w):
                u=z[0]
                for l in range(1,i): u=max(z[l],p*u+q*w+(1-p)*z[l-1])
                return p*u+q*w+(1-p)*z[i-1]-z[i]
            lo,hi=F(0),F(64)
            if gain(lo)>=0: h.append(F(0)); continue
            while True:                                    # secant on a convex increasing function, from the right: exact after finitely many pieces
                g1=gain(hi); e=F(1,10**9); s=(g1-gain(hi-e))/e; new=hi-g1/s
                if new==hi or g1==0: break
                hi=new
            h.append(hi)
        hs.append(h)
        if cost is None:
            phi=[b*(v[i+m]-v[i])-a for i in range(n-m)]; phis.append(phi); z=[max(b*v[i],b*v[i+m]-a) for i in range(n-m)]
        else: z=[F(0)]+[b*v[i]-cost for i in range(1,n)]
    return phis,hs
def W0():
    k=rnd.randint(1,3); c=[rnd.randint(1,4) for _ in range(k)]; return [(F(rnd.randint(0,8),4),F(x,sum(c))) for x in c]
fr=lambda: F(rnd.randint(0,10),10)
t0=time.time(); n3=0
while time.time()-t0<40:
    q=F(rnd.randint(1,10),10); r=fr(); m=rnd.randint(1,4); a=F(rnd.randint(0,12),10); b=F(rnd.randint(5,10),10); W=W0(); T=rnd.randint(1,4); d=F(rnd.randint(1,5),10)
    A,h=model(q,r,m,a,b,W,T,3); B,h2=model(q,r,m,a+d,b,W,T,3); n3+=1
    for x,y in zip(A,B): assert all(x[i]>=x[i+1] for i in range(len(x)-1)) and all(s>=t for s,t in zip(x,y))
    assert all(s<=t for x,y in zip(h,h2) for s,t in zip(x[1:],y[1:]))
W=[(F(1),F(9,10)),(F(0),F(1,10))]
g=lambda q,r,m,a: model(q,r,m,a,F(1),W,1,2)[1][1][2]
print("3. replenishment gain falls in stock and price, threshold rises with price:",n3,"random models, no failure | h(2) for q=1/2, 3/5:",g(F(1,2),F(0),3,F(1,5)),g(F(3,5),F(0),3,F(1,5)),"| r=0, 1/2:",g(F(1,2),F(0),1,F(1)),g(F(1,2),F(1,2),1,F(1)))
t0=time.time(); n4=nr=0
while time.time()-t0<30:
    q=F(rnd.randint(1,10),10); r=fr(); b=F(rnd.randint(5,10),10); W=W0(); mu=sum(w*p for w,p in W); T=rnd.randint(1,4); c=b*q*mu*F(rnd.randint(0,10),10); b2=b+(1-b)*F(rnd.randint(0,4),4); c2=c*F(rnd.randint(0,4),4)
    h=model(q,r,0,F(0),b,W,T,4,c)[1]; hb=model(q,r,0,F(0),b2,W,T,4,c)[1]; hc=model(q,r,0,F(0),b,W,T,4,c2)[1]; h1=model(F(1),r,0,F(0),b,W,T,4,c)[1]; n4+=1
    assert all(s<=t for x,y in zip(h,hb) for s,t in zip(x[1:],y[1:])) and all(s<=t for x,y in zip(h,hc) for s,t in zip(x[1:],y[1:]))
    assert all(x[i]>=x[i+1] for x in h1 for i in range(1,len(x)-1))
    r2=r+(1-r)*F(rnd.randint(1,4),4); hr=model(q,r2,0,F(0),b,W,T,4,c)[1]; nr+=any(s<t for x,y in zip(h,hr) for s,t in zip(x[1:],y[1:]))
print("4. search cost: rises in b, falls in c, falls in stock for q=1:",n4,"random models, no failure | h rose with r in",nr)
# 5. patroller on the path 1-2-3-4: attack at a node once she has been away d periods, lasting m periods; worst d <= D
def patrol(P,m,D):
    n=len(P); worst=None
    for i in range(n):
        x=[P[i][j] if j!=i else F(0) for j in range(n)]
        for d in range(1,D+1):
            s=sum(x)
            if s>0:
                y=x[:]
                for _ in range(m-1): y=[sum(y[a]*P[a][j] for a in range(n)) if j!=i else F(0) for j in range(n)]
                c=1-sum(y)/s; worst=c if worst is None or c<worst else worst
            x=[sum(x[a]*P[a][j] for a in range(n)) if j!=i else F(0) for j in range(n)]
    return worst
a=F(1,100); e=a**16; Z=F(0); lazy=[[a,1-a,Z,Z],[1-a-e,a,e,Z],[Z,e,a,1-a-e],[Z,Z,1-a,a]]
bestr=max(patrol([[Z,F(1),Z,Z],[F(i,40),F(l,40),1-F(i+l,40),Z],[Z,1-F(i+l,40),F(l,40),F(i,40)],[Z,Z,F(1),Z]],2,15) for i in range(0,41,2) for l in range(0,40-i,2))   # she must be able to cross the middle, else a node she never visits is open
print("5. patroller, m = 2, D = 15: lazy at the leaves",float(patrol(lazy,2,15)),"| best reflecting rule on a grid",bestr)
