"""Approximate solution h of the Poisson equation  L h + v1 = c  for the M/G/2 workload process, integer service atoms.
State (v,d): v = smaller residual workload, d = difference in [0,B].  h continuous, on each unit cell a polynomial of
degree (P,P) given by nodal values at X x X.  For v>=M: h(v,d)=h(M,d)+A(v^2-M^2)+(A d+beta(d))(v-M), beta(d) even and 1-periodic (nodal values beta_0..beta_P, symmetric), A=1/(2-lam m1)."""
import numpy as np,time,sys
from fractions import Fraction as Q
import os
P=int(os.environ.get('CERTP','4'))
X={4:[Q(0),Q(1,6),Q(1,2),Q(5,6),Q(1)],5:[Q(0),Q(1,8),Q(3,8),Q(5,8),Q(7,8),Q(1)],6:[Q(0),Q(1,12),Q(1,4),Q(1,2),Q(3,4),Q(11,12),Q(1)]}[P]; ND={4:6,5:8,6:12}[P]
Xf=np.array([float(x) for x in X])
VI=np.linalg.inv(np.vander(Xf,P+1,increasing=True))      # coef = VI @ nodal ;  value at t: t^k @ VI
def L(t): t=np.atleast_1d(t); return np.vander(t,P+1,increasing=True)@VI
def dL(t): t=np.atleast_1d(t); return np.array([[k*x**(k-1) if k else 0 for k in range(P+1)] for x in t])@VI
gp=(np.polynomial.legendre.leggauss(P)[0]+1)/2
def solve(at,w,lam,M,tol=1e-12,restart=120,verbose=False):
    B=max(at); w=np.array([float(x) for x in w]); lam=float(lam); m1=sum(a*x for a,x in zip(at,w)); A=1/(2-lam*m1)
    nd=B*P+1; nv=M*P+1; dn=np.concatenate([[j+x for x in Xf[:-1]] for j in range(B)]+[[B]]); vn=np.concatenate([[i+x for x in Xf[:-1]] for i in range(M+B+2)]+[[M+B+2]])
    NVX=(M+B+2)*P+1; vt=vn[nv:]
    E1=L(gp); K=dL(gp)+lam*E1; Kinv=np.linalg.inv(K[:,1:]); k0=K[:,0]
    # evaluation of h(v+d,s-d) at v=i+gp_c, d=j+X_b
    E2=[];sh=[]
    for b in range(P):
        t=gp+Xf[b]; e=np.floor(t+1e-15).astype(int); E2.append(np.array([L(tt-ee)[0] for tt,ee in zip(t,e)])); sh.append(e)
    idx=np.arange(M)[:,None]*P+np.arange(P+1)[None]
    vc=(np.arange(M)[:,None]+gp[None])          # collocation v
    LG=L(gp); LG1=L(1-gp)
    cls=np.minimum(np.arange(nd)%P,(P-np.arange(nd)%P)%P); nb=P//2+1; cnt=np.bincount(cls,minlength=nb)
    def ext(H,beta): return np.vstack([H,H[-1][None]+A*(vt**2-M*M)[:,None]+(A*dn+beta[cls])[None]*(vt-M)[:,None]])
    def Phi(H,beta):
        Hx=ext(H,beta); c=lam*sum(x*Hx[0,a*P] for a,x in zip(at,w))-lam*Hx[0,0]
        Hc=np.einsum('ca,ial->icl',E1,Hx[np.arange(M+B+1)[:,None]*P+np.arange(P+1)[None]])
        S=np.zeros((M,P,nd))
        for a,x in zip(at,w):
            S[:,:,a*P:]+=x*Hc[a:a+M,:,:nd-a*P]
            for J in range(a*P):
                j,b=divmod(J,P); col=Hx[:,a*P-J]
                for cc in range(P): S[:,cc,J]+=x*(col[idx+(j+sh[b][cc])*P]@E2[b][cc])
        g=lam*S+vc[:,:,None]-c
        # boundary v=0, along d
        N=np.zeros_like(H); 
        for j in range(B):
            s0=np.zeros(P)
            for a,x in zip(at,w):
                if a<=j: s0+=x*(LG@Hx[a*P,(j-a)*P:(j-a)*P+P+1])
                else:
                    blk=Hx[j*P:j*P+P+1,(a-j-1)*P:(a-j-1)*P+P+1]; s0+=x*np.einsum('ca,ab,cb->c',LG,blk,LG1)
            N[0,j*P+1:j*P+P+1]=Kinv@(lam*s0-c-k0*N[0,j*P])
        kk=Kinv@g.transpose(1,0,2).reshape(P,-1); kk=kk.reshape(P,M,nd); kv=Kinv@k0
        for i in range(M): N[i*P+1:i*P+P+1]=kk[:,i]-kv[:,None]*N[i*P][None]
        # beta from the equation at v=M
        s=np.zeros(nd)
        for a,x in zip(at,w):
            s[a*P:]+=x*Hx[(M+a)*P,:nd-a*P]
            for J in range(a*P): s[J]+=x*Hx[M*P+J,a*P-J]
        dh=lam*(s-Hx[M*P])+M-c
        return N,np.bincount(cls,weights=dh-2*A*M-A*dn,minlength=nb)/cnt,c
    def f(u): N,b,c=Phi(u[:-nb].reshape(nv,nd),u[-nb:]); return np.append(N.ravel(),b)
    n=nv*nd+nb; u=np.append((A*vn[:nv,None]**2+A*dn[None]*vn[:nv,None]).ravel(),np.zeros(nb))
    f0=f(np.zeros(n)); lin=lambda z:z-(f(z)-f0); t0=time.time()
    for cyc in range(8):                                  # GMRES on (I-T)u=f0
        r=f0-lin(u); beta=np.linalg.norm(r); 
        if verbose: print('  cycle',cyc,'res',np.abs(r).max(),round(time.time()-t0,1),flush=True)
        if np.abs(r).max()<tol*max(1,np.abs(u).max()): break
        V=[r/beta]; Hh=np.zeros((restart+1,restart)); 
        for k in range(restart):
            z=lin(V[k])
            for _ in range(2):
                for i in range(k+1): q=V[i]@z; Hh[i,k]+=q; z=z-q*V[i]
            Hh[k+1,k]=np.linalg.norm(z); V.append(z/Hh[k+1,k])
            if k%10==9 or k==restart-1:
                e=np.zeros(k+2); e[0]=beta; y,res,_,_=np.linalg.lstsq(Hh[:k+2,:k+1],e,rcond=None); rr=np.linalg.norm(Hh[:k+2,:k+1]@y-e)
                if rr<tol*max(1,np.abs(u).max()): break
        u=u+sum(yy*vv for yy,vv in zip(y,V))
    H=u[:-nb].reshape(nv,nd); N,b,c=Phi(H,u[-nb:])
    return dict(H=H,beta=u[-nb:],c=c,A=A,M=M,B=B)
if __name__=='__main__':
    ex={'F':([3,5,9],[Q(3,8),Q(9,16),Q(1,16)]),'D':([0,4,8],[Q(1,64),Q(27,32),Q(9,64)])}
    for lam in (Q(2,9),):
        for M in (30,60):
            for nm,(a,w) in ex.items():
                t=time.time(); r=solve(a,w,lam,M,verbose=False); print(nm,'load',float(lam*Q(9,4)),'M',M,'c %.10f'%r['c'],'beta',r['beta'],round(time.time()-t,1),'s',flush=True)
