# (1) P(Poisson(lam s) stationary killed walkers leave a vertex unvisited) / P(min eta <= -sqrt(2s)) : must be >= 1
# (2) negative controls for the filling scheme and the domination lemma (factor 2 lowered to 1/2 or 1): must fail sometimes
import numpy as np, math, sys, time
sys.argv=[sys.argv[0]]
src=open(__file__.replace('test_zhai_controls','test_lemmas')).read().split("worst=dict")[0]; exec(src)
rng=np.random.default_rng(7)
rmin=9e9; info=None; T0=time.time(); c=0; left=0; domfail=0; tot=0
while time.time()-T0<50:
    n=int(rng.integers(1,7)) if c%2 else int(rng.integers(2,7)); c+=1
    if n==1: continue
    W=rand_net(n,rng.choice(['s','w'])); lam=math.exp(rng.uniform(-6,1.5)); t=1/lam
    pi,P,L,U,g=setup(W,lam); gg=(g+g.T)/2
    Z=rng.multivariate_normal(np.zeros(n),gg,size=200000,method='eigh'); mn=-Z.min(1)
    for p in (0.5,0.1,0.01):
        s=np.quantile(mn,1-p)**2/2; pu=uncovered_prob(P,lam,pi,lam*s,range(n))
        if pu/p<rmin: rmin=pu/p; info=(n,lam,p,pu)
    for x in range(n):
        A=[v for v in range(n) if g[x,v]<=2*t+1e-12]
        if not A: continue
        K=P/(1+lam); B=[i for i in range(n) if i not in A]
        if B:
            H=np.linalg.solve(np.eye(len(B))-K[np.ix_(B,B)],K[np.ix_(B,A)]); M=K[np.ix_(A,A)]+K[np.ix_(A,B)]@H
            ent=np.zeros((n,len(A))); ent[A,range(len(A))]=1; ent[B]=H
        else: M=K[np.ix_(A,A)]; ent=np.eye(n)
        tot+=1; left+=filling(M,0.5*pi@ent,ent[x],None,5000)>1e-9
        ex=np.eye(n)[x]; m=3.0
        domfail+=uncovered_prob(P,lam,pi,0.5*m,A)>uncovered_prob(P,lam,ex,m,A)+1e-9
print('networks',c,'min ratio P(uncovered)/P(min eta<=-sqrt 2s) =',rmin,info)
print('controls with factor 1/2 instead of 2: filling left mass in',left,'of',tot,'; domination fails in',domfail,'of',tot)
