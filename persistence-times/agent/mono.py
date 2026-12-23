# Theorem 2(i) for Erlang periods: action as a function of heterogeneity + check of the mixing argument on real optimal paths
from action import *
import sys
P=(1.02,1.05,1.1,1.3,1.6,2,2.5,3,4,5,6.5,8,10,13,16,20,25)
def R(b,f,L,m,K=1024):
    M,t,z,mu,o=run(b,f,L,m,K,path=P); return M,t,z,o[1]+(o[1]-o[0])/15
print('two equal groups (d,2-d), m=2: V(d) ; must decrease as d decreases')
for b in (1.5,3,10,30):
    r=[]
    for d in (1,.9,.8,.6,.4,.2,.1,.05,.02):
        M,t,z,S=R(b,(.5,.5),(d,2-d),2); r.append(S)
    hom=np.log(b)-1+1/b
    print(b,'hom %.8f'%hom,['%.6f'%x for x in r],'decreasing',all(x>y for x,y in zip(r,r[1:])),flush=True)
# mixing check
rng=np.random.default_rng(5)
def pathcost(M,t,z,fl):   # cost of flux path given y,flux for model M (fluxes per population)
    n,m,k=M.n,M.m,M.k; y,a0,a=z; F=M.b*(y@M.lv); s=M.f-y.reshape(-1,k,m).sum(2)
    c=(a0*np.log(a0/(F[:,None]*s))-a0+F[:,None]*s).sum(1)+(a*np.log(a/(m*y))-a+m*y).sum(1)
    h=np.diff(t); return np.sum(h*(c[1:]+c[:-1])/2), np.abs(F).max()
def fluxes(M,z):
    n,m,k=M.n,M.m,M.k; y=z[:,:n];th=z[:,n:]; F=M.b*(y@M.lv); s=M.f-y.reshape(-1,k,m).sum(2)
    a0=F[:,None]*s*np.exp(th[:,::m]); thn=np.concatenate([th[:,1:],0*th[:,:1]],1).copy(); thn[:,m-1::m]=0
    return y,a0,m*y*np.exp(thn-th)
print('three groups, m=2: V(l1) >= cost of mixed path in population 2 >= V(l2)')
for trial in range(8):
    f=rng.dirichlet([2,2,2]); l2=rng.uniform(.05,3,3); l2/=f@l2
    # martingale kernel: random Q with row sums 1 and f Q = f : mixture of identity and pairwise averaging
    Q=np.eye(3)
    for _ in range(3):
        i,j=rng.choice(3,2,replace=False); c=rng.uniform(0,.8); T=np.eye(3); w=np.array([f[i],f[j]])/(f[i]+f[j])
        T[np.ix_([i,j],[i,j])]=(1-c)*np.eye(2)+c*np.array([w,w]); Q=Q@T
    l1=(f[:,None]*Q*l2[:,None]).sum(0)/f
    b=float(rng.choice([1.5,3,8]))
    M1,t,z,V1=R(b,f,l1,2,1024); M2,_,_,V2=R(b,f,l2,2,1024)
    y,a0,a=fluxes(M1,z); c1,_=pathcost(M1,t,(y,a0,a),None)
    U=(y.reshape(-1,3,2)/f[:,None]); y2=(np.einsum('ij,tjv->tiv',Q,U)*f[:,None]).reshape(-1,6)
    a02=np.einsum('ij,tj->ti',Q,a0/f)*f; a2=(np.einsum('ij,tjv->tiv',Q,a.reshape(-1,3,2)/f[:,None])*f[:,None]).reshape(-1,6)
    c2,_=pathcost(M2,t,(y2,a02,a2),None)
    print(b,'l1',np.round(l1,3),'l2',np.round(l2,3),'V1 %.7f (path cost %.7f)  mixed %.7f  V2 %.7f'%(V1,c1,c2,V2), V1>=c2-1e-6>=V2-1e-5,flush=True)
