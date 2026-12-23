# threshold violation search with the thesis's true cost cp(x,y)=p E[(D^y_{le}-(S-x))^+], up to the policy-irrelevant constant p E D^y
import numpy as np, sys, time
from arts5 import T
def expm(A):
    n=max(0,int(np.ceil(np.log2(max(1e-9,np.abs(A).sum(1).max()))))+6); B=A/2**n; E=np.eye(len(A)); X=np.eye(len(A))
    for k in range(1,14): X=X@B/k; E=E+X
    for _ in range(n): E=E@E
    return E
def cost(lam,q,S,le,M):
    K=len(lam)
    if le==0 or S==0: return [[max(0,x-S)]*K if S else [x]*K for x in range(M+1)]
    N=(S+1)*K; G=np.zeros((N,N)); f=lambda c,y:c*K+y
    for c in range(S+1):
        for y in range(K):
            if c<S: G[f(c,y),f(c+1,y)]+=lam[y]; G[f(c,y),f(c,y)]-=lam[y]
            for z in range(K):
                if z!=y: G[f(c,y),f(c,z)]+=q[y][z]; G[f(c,y),f(c,y)]-=q[y][z]
    E=expm(G*le); out=[]
    for x in range(M+1):
        out.append([float(x-S) if x>=S else -sum(E[f(0,y),f(c,z)]*min(c,S-x) for c in range(S+1) for z in range(K)) for y in range(K)])
    return out
def ev(t,p,full=False):
    M,K=t.M,t.K; mu2,lam,q,s,cf,al,le=p; mu=[1.,mu2]; EL=(1-np.prod([u/(u+al) for u in mu]))/al; ce=cf*EL
    V,acc,D=t.solve(mu,lam,q,cost(lam,q,s,le,M),ce,al)
    if not acc.any() or max(t.n[acc])>M-3: return None
    p1,p2=t.P(V); a,b=D[t.i10],D[t.i01]; ok=np.isfinite(a)&np.isfinite(b)&(p1<-1e-7*ce)
    if full: return V,acc,D,p1,ce
    if not ok.any(): return 1+float(p1.min()/ce),None,None,None
    g=np.where(ok,np.maximum(a-ce,ce-b),9e9)/ce; k=int(np.argmin(g)); return float(g[k]),t.tr[k],float(p1[k]/ce),int(max(t.n[acc]))
if __name__=="__main__":
    rng=np.random.default_rng(int(sys.argv[1])); T0=float(sys.argv[2]); M=int(sys.argv[3]); K=int(sys.argv[4]); t0=time.time(); t=T(M,K)
    def start():
        # 0 = quiet, 1 = burst, 2.. = other
        lam=[.001,1e4]+[float(rng.choice([.001,.1,1,10])) for _ in range(K-2)]; q=[[0 if i==j else float(rng.choice([.001,.1,.5,1,3])) for j in range(K)] for i in range(K)]
        q[0][1]=1.; q[1][0]=10.
        return [.5,lam,q,2,float(rng.uniform(.3,.95)),.1,float(rng.choice([0,.01,.1,1]))]
    def mut(p):
        p=[p[0],list(p[1]),[list(r) for r in p[2]],p[3],p[4],p[5],p[6]]
        for _ in range(int(rng.integers(1,4))):
            k=int(rng.choice([0,1,2,2,3,4,4,4,5,6,6])); f=float(rng.choice([.2,.5,.8,.95,.99,1.01,1.05,1.25,2,5]))
            if k==0: p[0]=min(50,max(.01,p[0]*f))
            elif k==1: i=rng.integers(K); p[1][i]=min(1e5,max(1e-4,p[1][i]*f))
            elif k==2: i,j=rng.integers(K,size=2); p[2][i][j]=min(300.,max(1e-4,p[2][i][j]*f)) if i!=j else 0
            elif k==3: p[3]=max(1,p[3]+int(rng.choice([-1,1])))
            elif k==4: p[4]=min(.995,max(.005,p[4]*f))
            elif k==5: p[5]=min(2.,max(.003,p[5]*f))
            else: p[6]=0. if rng.random()<.1 else min(20.,max(1e-3,p[6]*f))
        return p
    glob=2;n=0
    while time.time()-t0<T0:
        cur=start(); cv=ev(t,cur); n+=1
        if cv is None: continue
        fail=0
        while fail<200 and time.time()-t0<T0:
            p=mut(cur); r=ev(t,p); n+=1
            if r and r[0]<cv[0]-1e-10: cv=r; cur=p; fail=0
            else: fail+=1
        if cv[0]<glob: glob=cv[0]; print('G/ce %.4g'%cv[0],cv[1:],cur,flush=True)
    print('evals',n)
