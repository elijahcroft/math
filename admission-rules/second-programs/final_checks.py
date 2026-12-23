import sys
from loss3_exact import run,F
from loss3 import make,solve
import numpy as np, random, time
# (a) condition (6.4) of Zayas-Caban & Lewis is not enough: one server, class 1 departs at rate 1 (mu=beta=1/2,R=4,K=0 -> 2 per customer), class 2 at rate 20 (mu=beta=10,R=2 -> 1 per customer)
for al in (F(0),F(1,100),F(1)):
    d,g,ties,gap=run(1,[F(10),F(10)],[F(1),F(20)],[F(2),F(1)],al); print("(a) alpha",al,"gain of accepting class1, class2 when idle:",d[(0,0)],[round(float(x),4) for x in d[(0,0)]],"ties",ties)
# (b) Theorem 2 with two and with three classes: class 0 has largest reward RATE a_c=d_c*r_c>=0 and smallest departure rate
rnd=random.Random(4); lu=lambda a,b:10**rnd.uniform(a,b); 
for C in (2,3):
    Ms={m:make(m,C) for m in (1,2,3,4)}; t0=time.time(); n=bad=0; worst=9
    while time.time()-t0<18:
        m=rnd.choice([1,2,3,4]); M=Ms[m]; S,ix,up,dn=M; dep=sorted(lu(-1.5,1.5) for _ in range(C)); a=sorted((lu(-1,1) for _ in range(C)),reverse=True)
        if rnd.random()<.4: a[1]=a[0]
        if rnd.random()<.3: dep[1]=dep[0]
        lam=[lu(-1.5,2) for _ in range(C)]; al=rnd.choice([0,lu(-3,1)])
        v,g,d=solve(M,lam,[dep[c]*np.arange(m+1) for c in range(C)],[a[c]*np.arange(m+1) for c in range(C)],al); n+=1
        w=np.nanmin(d[:,0])/np.nanmax(abs(d)); worst=min(worst,w); bad+= w<-1e-8
    print("(b) classes",C,"systems",n,"class 0 refused somewhere:",bad,"smallest relative gain",float(worst))
# (c) Down, Koole, Lewis: three classes, one server, abandonments, class 1 has largest reward and largest abandonment rate -> always serve it first
import itertools
def ab(N,lam,mu,b,R,al):
    S=list(itertools.product(range(N+1),repeat=3)); ix={s:k for k,s in enumerate(S)}; n=len(S); k=np.arange(n); X=np.array(S); G=np.zeros((n,n))
    dn=np.array([[ix[s[:c]+(max(0,s[c]-1),)+s[c+1:]] for c in range(3)] for s in S]); up=np.array([[ix[s[:c]+(min(N,s[c]+1),)+s[c+1:]] for c in range(3)] for s in S])
    for c in range(3): np.add.at(G,(k,up[:,c]),lam[c]); np.add.at(G,(k,dn[:,c]),b[c]*X[:,c])
    act=np.where(X[:,0]>0,0,np.where(X[:,1]>0,1,2))
    for it in range(60):
        P=G.copy(); on=X[k,act]>0; np.add.at(P,(k,dn[k,act]),mu*on); r=mu*on*np.array(R)[act]; v=np.linalg.solve(np.diag(P.sum(1)+al)-P,r)
        q=np.where(X>0,np.array(R)[None,:]+v[dn]-v[:,None],-np.inf); q=np.where(X.sum(1)[:,None]==0,0,q); new=q.argmax(1); tol=1e-10*(1+abs(v).max())
        new=np.where(q[k,new]>q[k,act]+tol,new,act)
        if (new==act).all(): break
        act=new
    return X,q
t0=time.time(); n=bad=0
while time.time()-t0<40:
    b=sorted((lu(-1.5,1) for _ in range(3)),reverse=True); b=[b[0]]+rnd.sample(b[1:],2); R=[1,rnd.random()**.3,rnd.random()**.3]; X,q=ab(6,[lu(-2,.3) for _ in range(3)],lu(-1,1.3),b,R,lu(-2,0)); n+=1
    m=(X[:,0]>0)&(X.max(1)<=3); bad+= np.max(np.max(q[m][:,1:],1)-q[m][:,0])>1e-7
print("(c) systems",n,"violations",bad)
