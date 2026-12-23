# Taylor-Wang 2025: V(x_e) (no reneging) against V^(x^_e) (reneging); mu=1. batch floating point
import numpy as np, sys
def idx(m):
    return {(i,j):k for k,(i,j) in enumerate((i,j) for j in range(1,m+2) for i in range(1,j+1))}
def phi(m,lam,q,th,p,ren):
    """E exp(-th W_{i,j}) ; arrays lam,q,th,p same shape (B,)"""
    I=idx(m); n=len(I); B=len(lam)
    A=np.zeros((B,n,n)); b=np.zeros((B,n))
    for (i,j),k in I.items():
        A[:,k,k]+=lam+1+th
        if j<m: A[:,k,I[(i,j+1)]]-=lam
        elif j==m:
            A[:,k,I[(i,j+1)]]-=lam*p; A[:,k,k]-=lam*(1-p)
        else: A[:,k,k]-=lam
        if i==1:
            b[:,k]+=q; A[:,k,I[(j,j)]]-=(1-q)
        else:
            if j==m+1 and ren:
                A[:,k,I[(i-1,j-1)]]-=q+(1-q)*(1-p); A[:,k,I[(i-1,j)]]-=(1-q)*p
            else:
                A[:,k,I[(i-1,j-1)]]-=q; A[:,k,I[(i-1,j)]]-=(1-q)
    x=np.linalg.solve(A,b[...,None])[...,0]
    return np.stack([x[:,I[(i,i)]] for i in range(1,m+2)],1)
def stat(m,lam,q,p,ren):
    B=len(lam); pi=np.ones((B,m+2))
    for s in range(1,m+2):
        up=lam*(p if s==m+1 else 1); dn=q+((1-q)*(1-p) if (ren and s==m+1) else 0)
        pi[:,s]=pi[:,s-1]*up/dn
    return pi/pi.sum(1,keepdims=True)
def eqR(m,lam,q,th,v):
    lo=np.zeros_like(lam); hi=np.ones_like(lam)
    for _ in range(45):
        mid=(lo+hi)/2; f=phi(m,lam,q,th,mid,True)[:,m]
        up=f>v; lo=np.where(up,mid,lo); hi=np.where(up,hi,mid)
    return (lo+hi)/2
def compare(m,lam,q,th,p):
    a=phi(m,lam,q,th,p,False); v=a[:,m]
    ph=eqR(m,lam,q,th,v); c=phi(m,lam,q,th,ph,True)
    zN=a-v[:,None]; zR=c-v[:,None]
    V=(stat(m,lam,q,p,False)[:,:m]*zN[:,:m]).sum(1); VR=(stat(m,lam,q,ph,True)[:,:m]*zR[:,:m]).sum(1)
    return V,VR,ph,v,zN,zR
if __name__=="__main__":
    # their table 5.2: theta .05? lam .4 mu .7 q .2 ; v = 1/R = .5 with R=2,v=1
    for th,lam,mu in((.05,.4,.7),(.04,.4,.55)):
        L=np.array([lam/mu]);Q=np.array([.2]);T=np.array([th/mu])
        for ren in(False,True):
            lo,hi=0.,1.
            for _ in range(50):
                mid=(lo+hi)/2
                if phi(2,L,Q,T,np.array([mid]),ren)[0,2]*2>1: lo=mid
                else: hi=mid
            p=np.array([lo]); z=2*phi(2,L,Q,T,p,ren)[0]-1; s=stat(2,L,Q,p,ren)[0]
            print(th,lam,mu,ren,2+lo,z,(s[:2]*z[:2]).sum(), 'with N-type stationary law:',(stat(2,L,Q,p,False)[0][:2]*z[:2]).sum())
    rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 1)
    for m in(1,2,3,4,5):
        best=(-9,);cnt=0;tot=0
        for rep in range(12):
            B=1500 if m<5 else 700
            lam=10**rng.uniform(-2,1.5,B); q=rng.uniform(0.01,.999,B); th=10**rng.uniform(-3,1.5,B); p=rng.uniform(0.001,.999,B)
            V,VR,ph,v,zN,zR=compare(m,lam,q,th,p)
            r=(VR-V)/V; k=np.argmax(r); cnt+=(r>1e-9).sum(); tot+=B
            if r[k]>best[0]: best=(r[k],lam[k],q[k],th[k],p[k],ph[k],V[k],VR[k],v[k])
        print(m,'failures',cnt,'of',tot,'best',best)
