# general stochastic W (zero diagonal), birth-death Moran: check  sum_v (1-T_v) x_v >= 0  for r>1 and r<1
import numpy as np
rng=np.random.default_rng(3)
def fixall(W,r):
    N=len(W); K=1<<N; A=np.eye(K); b=np.zeros(K); b[K-1]=1
    for S in range(1,K-1):
        m=np.array([(S>>i)&1 for i in range(N)],float)
        up=r*(m@W)*(1-m); dn=((1-m)@W)*m; T=up.sum()+dn.sum()
        for x in range(N):
            if up[x]>0: A[S,S|1<<x]-=up[x]/T
            if dn[x]>0: A[S,S&~(1<<x)]-=dn[x]/T
    return np.linalg.solve(A,b)
if __name__=="__main__":
    mn={'r>1':9.,'r<1':9.}; bad={'r>1':0,'r<1':0}; ex={}
    for t in range(1500):
        N=rng.integers(3,7); W=rng.random((N,N))**rng.choice([1,3,8]); 
        if t%3==0: W=W*(rng.random((N,N))<.6)
        np.fill_diagonal(W,0)
        for i in range(N): W[i,(i+1)%N]+=1e-3
        W/=W.sum(1,keepdims=True); T=W.sum(0)
        for key in mn:
            r=1+rng.random()*rng.choice([1,5,30]); r=r if key=='r>1' else 1/r
            f=fixall(W,r); x=np.array([f[1<<i] for i in range(N)])
            v=((1-T)*x).sum()/x.sum()
            if v<-1e-9: bad[key]+=1; 
            if v<mn[key]: mn[key]=v; ex[key]=(N,r,v)
    print(bad,mn,ex)
