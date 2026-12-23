# Haviv-Ravner accumulating priority with bought rates: b_1<...<b_N, loads r_i. C_i=b_i/D_i(b). sign of det d log C/d log b
import numpy as np,sys
def logC(B,r): # B: (batch,N) log b sorted ascending
    b=np.exp(B);n=b.shape[1];W=np.zeros_like(b);D=np.zeros_like(b);w=1/(1-r.sum(1))
    for i in range(n):
        a=b[:,i];num=w-sum((r[:,k]*W[:,k]*(1-b[:,k]/a) for k in range(i)),0*w)
        den=1-sum((r[:,k]*(1-a/b[:,k]) for k in range(i+1,n)),0*w)
        W[:,i]=num/den
        D[:,i]=(sum(r[:,k]*W[:,k]*b[:,k]/a for k in range(i+1))+W[:,i]*sum((r[:,k]*a/b[:,k] for k in range(i+1,n)),0*w))/den
    return B-np.log(D),W,D
def jac(B,r,h=1e-5):
    n=B.shape[1];J=np.zeros((B.shape[0],n,n))
    for k in range(n):
        E=np.zeros(n);E[k]=h
        J[:,:,k]=(logC(B+E,r)[0]-logC(B-E,r)[0])/(2*h)
    return J
if __name__=="__main__":
    rng=np.random.default_rng(int(sys.argv[1]))
    for n in(2,3,4,5,6,8,12):
        mn=9;neg=0;tot=0;mind=9;negd=0
        for _ in range(20):
            M=20000 if n<8 else 5000
            gaps=10**rng.uniform(-3.5,1.2,(M,n));gaps[rng.uniform(size=(M,n))<.2]=2e-4
            B=np.cumsum(gaps,1);r=rng.dirichlet(np.ones(n)*rng.choice([.1,.3,1]),M)*(1-10**rng.uniform(-5,0,(M,1)))
            r=np.maximum(r,1e-9);J=jac(B,r);d=np.linalg.det(J);ok=np.isfinite(d);d=d[ok]
            tot+=len(d);neg+=(d<0).sum();mn=min(mn,d.min());dg=np.einsum('kii->ki',J[ok]);mind=min(mind,dg.min())
        print(n,tot,'det<0:',neg,'min det',round(mn,5),'min diagonal',round(mind,5),flush=True)
