# Simonovits 1976: GI/M/c, thresholds n; interarrival law = random mixture of Erlang(k,a). b=1/mu=1.
# p(n)=P(join), w(n)=mean time in system of joiners, m_n=(p_n w_n-p_{n-1}w_{n-1})/(p_n-p_{n-1}), W_{n-1}=n/c (n>=c), E_n=m_n-W_{n-1}
import numpy as np,sys
def T(N,c,mix):
    Q=np.zeros((N+1,N+1))
    for i in range(1,N+1): d=min(i,c);Q[i,i]=-d;Q[i,i-1]=d
    M=np.zeros_like(Q)
    for w,k,a in mix: M+=w*np.linalg.matrix_power(np.linalg.inv(np.eye(N+1)-Q/a),k)
    return M
def stats(N,c,mix):
    M=T(N,c,mix);p=[];pw=[]
    for n in range(1,N+1):
        P=np.array([M[min(i+1,n),:n+1] for i in range(n+1)]);A=P.T-np.eye(n+1);A[-1]=1;b=np.zeros(n+1);b[-1]=1
        x=np.linalg.solve(A,b);p.append(x[:n].sum());pw.append(sum(x[i]*(1 if i<c else (i+1)/c) for i in range(n)))
    return np.array(p),np.array(pw)
if __name__=="__main__":
    rng=np.random.default_rng(int(sys.argv[1]))
    for c in(1,2,3,5):
        cnt=np.zeros(4,int);tot=0;w=np.full(3,9.)
        for _ in range(1500):
            N=c+6;K=rng.integers(1,4);ww=rng.dirichlet(np.ones(K)*rng.choice([.3,1]));lam=c*10**rng.uniform(-1,1)
            mix=[(ww[i],k,k*lam*10**rng.uniform(-1.5,1.5)) for i,k in enumerate(rng.integers(1,12,K))]
            p,pw=stats(N,c,mix)
            m=np.diff(pw)/np.diff(p) # m_n for n=2..N
            n=np.arange(2,N+1);good=(n>=c)&(np.diff(p)>1e-9);E=(m-np.maximum(n,c)/c)[good];pp=p[1:][good]
            if len(E)<3: continue
            tot+=1;tol=1e-6*np.abs(E).max()+1e-7
            cnt[0]+=(np.diff(E)<-tol).any();cnt[1]+=(np.diff(pp*E)<-tol).any();cnt[2]+=(E<-tol).any();cnt[3]+=(np.diff(m[good])<-tol).any()
        print('c',c,tot,'E_n decreasing somewhere',cnt[0],'p E decreasing',cnt[1],'E<0',cnt[2],'m_n decreasing',cnt[3],flush=True)
