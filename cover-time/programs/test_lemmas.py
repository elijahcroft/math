# Checks of the individual lemmas on random reversible networks (floating point, small n; exact inclusion-exclusion).
import numpy as np, itertools, math, sys, time
rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 1)
def rand_net(n,kind):
    W=np.zeros((n,n))
    perm=rng.permutation(n)
    for i in range(1,n):
        a,b=perm[i],perm[rng.integers(0,i)]
        W[a,b]=W[b,a]=1
    for i in range(n):
        for j in range(i):
            if rng.random()<0.25: W[i,j]=W[j,i]=1
    if kind=='w':                      # very uneven weights
        E=np.exp(rng.normal(0,2.5,(n,n))); E=np.triu(E,1); E=E+E.T; W=W*E
    return W
def setup(W,lam):
    c=W.sum(1); pi=c/c.sum(); P=W/c[:,None]; n=len(c)
    L=np.eye(n)-P
    U=lam*np.linalg.inv(lam*np.eye(n)+L)       # killed-walk endpoint kernel
    g=U/lam/pi[None,:]                          # density
    return pi,P,L,U,g
def hitprob(P,lam,S):
    # P_x(hit S before killing), rate-1 jumps, killing rate lam
    n=len(P); S=list(S); R=[i for i in range(n) if i not in S]
    h=np.ones(n)
    if R:
        A=(1+lam)*np.eye(len(R))-P[np.ix_(R,R)]
        h[R]=np.linalg.solve(A,P[np.ix_(R,S)].sum(1))
    return h
def uncovered_prob(P,lam,start,m,A):
    # Poisson(m) walkers from law `start`: P(some vertex of A unvisited)
    A=list(A); tot=0
    for r in range(1,len(A)+1):
        for S in itertools.combinations(A,r):
            tot+=(-1)**(r+1)*math.exp(-m*start@hitprob(P,lam,S))
    return tot
def filling(M,mu,nu,G,it=200000):
    mu=mu.copy();nu=nu.copy()
    for _ in range(it):
        s=np.minimum(mu,nu); nu=nu-s; mu=(mu-s)@M
        if mu.sum()<1e-15: break
    return nu.sum()
worst=dict(E2=0,rost=0,dom=-9,zhai=-9,S6a=-9,S6b=-9,sum1=0,diag=0,both=-9)
T0=time.time(); cnt=0
while time.time()-T0<50:
    n=int(rng.integers(2,8)); W=rand_net(n,rng.choice(['s','w'])); lam=math.exp(rng.uniform(-6,1.5)); t=1/lam
    pi,P,L,U,g=setup(W,lam); cnt+=1
    d=np.sqrt(pi); Ls=(d[:,None]*L/d[None,:]); Ls=(Ls+Ls.T)/2
    ev,V=np.linalg.eigh(Ls); 
    Gs=sum(np.outer(V[:,i],V[:,i])/ev[i] for i in range(1,n)); G=Gs/d[:,None]/d[None,:]
    q=g/np.diag(g)[None,:]
    tau=pi*np.diag(g)/t
    worst['sum1']=max(worst['sum1'],abs((q@tau)-1).max())
    # G(y,y)=E_pi T_y and Lemma 3: E_pi T_y <= t(sum pi/q -1)
    for y in range(n):
        R=[i for i in range(n) if i!=y]
        h=np.zeros(n); h[R]=np.linalg.solve(L[np.ix_(R,R)],np.ones(n-1))
        worst['diag']=max(worst['diag'],abs(pi@h/G[y,y]-1))
        worst['E2']=max(worst['E2'],(pi@h)/(t*((pi/q[:,y]).sum()-1)))
    # Lemma 2: filling scheme + domination
    for x in range(n):
        A=[v for v in range(n) if g[x,v]<=2*t+1e-12]
        if not A: continue
        # trace of jump chain on A (killed): entrance laws and one-step kernel
        n_=n; K=P/(1+lam); B=[i for i in range(n) if i not in A]
        if B:
            H=np.linalg.solve(np.eye(len(B))-K[np.ix_(B,B)],K[np.ix_(B,A)])
            M=K[np.ix_(A,A)]+K[np.ix_(A,B)]@H
            ent=np.zeros((n,len(A))); ent[A,range(len(A))]=1; ent[B]=H
        else: M=K[np.ix_(A,A)]; ent=np.eye(n)
        nu=ent[x]; mu=2*pi@ent
        worst['rost']=max(worst['rost'],filling(M,mu,nu,None,20000))
        m=math.exp(rng.uniform(-1,4)); ex=np.eye(n)[x]
        worst['dom']=max(worst['dom'],uncovered_prob(P,lam,pi,2*m,A)-uncovered_prob(P,lam,ex,m,A))
    # Step 6 increments
    C=G-np.array(U@G@U.T)
    for x in range(n):
        for y in range(x):
            a=C[x,x]+C[y,y]-2*C[x,y]; b=g[x,x]+g[y,y]-2*g[x,y]
            worst['S6b']=max(worst['S6b'],a-2*b); worst['S6a']=max(worst['S6a'],-a)
    # Zhai: P(uncovered by Poisson(lam s) pi-walkers) >= P(min eta <= -sqrt(2s))
    if cnt%5==0:
        gg=(g+g.T)/2; s=np.diag(g).max()*math.exp(rng.uniform(-2,1.0))
        Z=rng.multivariate_normal(np.zeros(n),gg,size=100000,method='eigh')
        pg=(Z.min(1)<=-math.sqrt(2*s)).mean(); pu=uncovered_prob(P,lam,pi,lam*s,range(n))
        worst['zhai']=max(worst['zhai'],(pg-pu)/math.sqrt(max(pg*(1-pg),1e-5)/100000))
    # two-point bound: P_x(both) <= q_x(y)q_y(y')+q_x(y')q_y'(y)
    for y in range(n):
        for z in range(y):
            hs=hitprob(P,lam,[y,z]); r=q[:,y]+q[:,z]-hs
            worst['both']=max(worst['both'],(r-(q[:,y]*q[y,z]+q[:,z]*q[z,y])).max())
print('networks',cnt); print(worst)
