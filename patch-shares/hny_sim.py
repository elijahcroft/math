# linear patch model, noise of rank one: two solutions, same noise, started at different vertices. Hilbert distance -> 0
import numpy as np
rng=np.random.default_rng(3)
def expm(A):
    k=12; B=np.eye(len(A))+A/2**k+(A/2**k)@(A/2**k)/2
    for _ in range(k): B=B@B
    return B
for n,Dtype in ((3,'cycle'),(4,'cycle'),(5,'random')):
    D=np.zeros((n,n))
    for i in range(n): D[i,(i+1)%n]=.5
    if Dtype=='random': D+=rng.random((n,n))*(rng.random((n,n))<.3)
    np.fill_diagonal(D,0); D-=np.diag(D.sum(1)); a=rng.normal(size=n); sg=2*rng.normal(size=n)
    dt=.01; P=expm(D.T*dt); x=np.eye(n)[0]; y=np.eye(n)[n-1]; out=[]
    for k in range(1,3001):
        w=np.exp((a-sg**2/2)*dt+sg*rng.normal()*np.sqrt(dt)); x=P@(w*x); y=P@(w*y); x/=x.sum(); y/=y.sum()
        if k in (100,500,1000,2000,3000): 
            r=np.log(x/y); out.append('%.1e'%(r.max()-r.min()))
    print(n,Dtype,'noise rank 1, Hilbert distance at t=1,5,10,20,30:',out)
