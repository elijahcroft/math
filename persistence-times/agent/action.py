# Program 1: extinction action for k-group SIS, Erlang-m infectious period (gamma=1), equal susceptibility.
# Hamiltonian boundary value problem, 4th order Lobatto collocation, Newton, batch-QR cyclic reduction.
import numpy as np
class Model:
    def __init__(s,b,f,L,m):
        s.b=float(b);s.f=np.array(f,float);s.L=np.array(L,float);s.m=m;s.k=len(f);s.n=s.k*m
        lo,hi=0.,10*s.b
        while True:            # D for formula A
            for _ in range(200):
                D=(lo+hi)/2
                if s.b*np.sum(s.f*s.L/(1+s.L*D))>1: lo=D
                else: hi=D
            break
        s.D=D; s.A=np.sum(s.f*np.log1p(s.L*D))-D/s.b
        lo,hi=0.,10*s.b        # D_m
        for _ in range(200):
            D=(lo+hi)/2; q=1/(1+s.L*D)
            if s.b/m*np.sum(s.f*s.L*sum(q**v for v in range(1,m+1)))>1: lo=D
            else: hi=D
        s.Dm=D
        s.ys=np.repeat(s.f*(1-1/s.b)/m,m); s.th=np.concatenate([[-(m+1-v)*np.log1p(l*D) for v in range(1,m+1)] for l in s.L])
        s.zL=np.concatenate([s.ys,0*s.ys]); s.zR=np.concatenate([0*s.ys,s.th])
        s.lv=np.repeat(s.L,m)     # lambda per compartment
    def rhs(s,z):
        # z shape (N,2n) -> zdot, H-gradient, jac of zdot
        n,m,k,b=s.n,s.m,s.k,s.b; N=len(z); y=z[:,:n];t=z[:,n:]
        # H(y,t)= b*(lv.y)*sum_i (f_i - sum_v y_iv)(e^{t_i1}-1) + m sum_i sum_v y_iv (e^{t_i,v+1 - t_iv}-1)
        F=b*(y@s.lv); Yi=y.reshape(N,k,m).sum(2); si=s.f-Yi; E1=np.exp(t[:,::m]); G=(si*(E1-1)).sum(1)
        Hy=np.zeros((N,n));Ht=np.zeros((N,n));HH=np.zeros((N,2*n,2*n))
        Hy+=b*s.lv*G[:,None]
        for i in range(k):
            a=i*m
            Hy[:,a:a+m]-= (F*(E1[:,i]-1))[:,None]
            Ht[:,a]+=F*si[:,i]*E1[:,i]
            HH[:,n+a,n+a]+=F*si[:,i]*E1[:,i]
            # y-y : d/dy_p [b lv_q G - F(E1_i-1) 1_{q in i}]
            dG=np.zeros((N,n)); dG[:,a:a+m]=-(E1[:,i]-1)[:,None]
            HH[:,:n,:n]+= b*s.lv[None,:,None]*dG[:,None,:] + b*s.lv[None,None,:]*dG[:,:,None]
            # y - t_i1
            c=np.outer(si[:,i]*E1[:,i],b*s.lv); c[:,a:a+m]-=(F*E1[:,i])[:,None]
            HH[:,:n,n+a]+=c; HH[:,n+a,:n]+=c
            for v in range(m):
                j=a+v
                e=np.exp((t[:,j+1] if v<m-1 else 0)-t[:,j]); Hy[:,j]+=m*(e-1)
                w=m*y[:,j]*e
                Ht[:,j]-=w; HH[:,n+j,n+j]+=w; HH[:,j,n+j]-=m*e; HH[:,n+j,j]-=m*e
                if v<m-1:
                    Ht[:,j+1]+=w; HH[:,n+j+1,n+j+1]+=w; HH[:,n+j,n+j+1]-=w; HH[:,n+j+1,n+j]-=w
                    HH[:,j,n+j+1]+=m*e; HH[:,n+j+1,j]+=m*e
        g=np.concatenate([Hy,Ht],1)
        f=np.concatenate([Ht,-Hy],1)
        J=np.concatenate([HH[:,n:,:],-HH[:,:n,:]],1)
        return f,J,g,HH
def solve_cr(A,B,c,Ba,Bb,d):
    # A_j z_j + B_j z_{j+1} + (param cols) = rhs ; c has shape (K,N,r). returns recursion solution
    N=A.shape[1]; stack=[]
    while len(A)>1:
        K=len(A); assert K%2==0
        A1,B1,c1=A[0::2],B[0::2],c[0::2]; A2,B2,c2=A[1::2],B[1::2],c[1::2]
        Q,R=np.linalg.qr(np.concatenate([B1,A2],1),mode='complete'); Qt=Q.transpose(0,2,1)
        Z=np.zeros_like(A1)
        L=Qt@np.concatenate([A1,Z],1); Rr=Qt@np.concatenate([Z,B2],1); cc=Qt@np.concatenate([c1,c2],1)
        stack.append((R[:,:N],L[:,:N],Rr[:,:N],cc[:,:N])); A,B,c=L[:,N:],Rr[:,N:],cc[:,N:]
    return A[0],B[0],c[0],stack
def back(stack,z):  # z list of nodes (2, N, r-combined)
    for R,L,Rr,cc in reversed(stack):
        mid=np.linalg.solve(R,cc-L@z[:-1]-Rr@z[1:])
        new=np.zeros((2*len(mid)+1,)+z.shape[1:]); new[0::2]=z; new[1::2]=mid; z=new
    return z
def newton(M,t,z,mu=0.,tol=1e-12,itmax=40,verbose=False):
    n=M.n;N=2*n;K=len(t)-1;h=np.diff(t)[:,None]
    JL=M.rhs(M.zL[None])[1][0]; JR=M.rhs(M.zR[None])[1][0]
    def left(J,sign):
        w,V=np.linalg.eig(J.T); idx=np.where(w.real*sign>0)[0]; assert len(idx)==n,(w)
        X=np.concatenate([V[:,idx].real,V[:,idx].imag],1); U,S,_=np.linalg.svd(X); return U[:,:n].T
    PL=left(JL,-1); PR=left(JR,1)
    z=z.copy(); j0=np.argmin(np.abs(t)); ph=np.concatenate([np.ones(n),np.zeros(n)]); target=0.5*M.ys.sum()
    I=np.eye(N)
    for it in range(itmax):
        f,J,g,HH=M.rhs(z); f=f+mu*g; Jt=J+mu*HH
        zm=(z[:-1]+z[1:])/2+h/8*(f[:-1]-f[1:])
        fm,Jm,gm,Hm=M.rhs(zm); fm=fm+mu*gm; Jm=Jm+mu*Hm
        hh=h[:,:,None]
        res=z[1:]-z[:-1]-h/6*(f[:-1]+4*fm+f[1:])
        A=-I-hh/6*(Jt[:-1]+4*Jm@(I/2+hh/8*Jt[:-1])); B=I-hh/6*(Jt[1:]+4*Jm@(I/2-hh/8*Jt[1:]))
        dmu=-h/6*(g[:-1]+4*gm+g[1:]+4*np.einsum('aij,aj->ai',Jm,h/8*(g[:-1]-g[1:])))
        rhs=np.stack([-res,-dmu],2)          # z = z_a + mu_step*z_b , affine in unknown z0,zK
        # split at j0 with phase condition: need z at j0. use cyclic reduction on both halves
        A1,B1,c1,s1=solve_cr(A[:j0],B[:j0],rhs[:j0],None,None,None)
        A2,B2,c2,s2=solve_cr(A[j0:],B[j0:],rhs[j0:],None,None,None)
        big=np.zeros((3*N+1,3*N+1)); r=np.zeros(3*N+1)
        big[:N,:N]=A1;big[:N,N:2*N]=B1;big[:N,-1]=-c1[:,1];r[:N]=c1[:,0]
        big[N:2*N,N:2*N]=A2;big[N:2*N,2*N:3*N]=B2;big[N:2*N,-1]=-c2[:,1];r[N:2*N]=c2[:,0]
        big[2*N:2*N+n,:N]=PL;r[2*N:2*N+n]=-PL@(z[0]-M.zL)
        big[2*N+n:3*N,2*N:3*N]=PR;r[2*N+n:3*N]=-PR@(z[-1]-M.zR)
        big[3*N,N:2*N]=ph; r[3*N]=target-z[j0]@ph
        s=np.linalg.solve(big,r); dm=s[-1]
        vec=np.array([1.,dm])
        s1=[(a,b_,c_,(d_@vec)[...,None]) for a,b_,c_,d_ in s1]; s2=[(a,b_,c_,(d_@vec)[...,None]) for a,b_,c_,d_ in s2]
        dz=np.concatenate([back(s1,np.stack([s[:N],s[N:2*N]])[...,None])[:-1],back(s2,np.stack([s[N:2*N],s[2*N:3*N]])[...,None])])[...,0]
        nd=np.abs(dz).max(); fac=min(1.,0.7/nd)
        z=z+fac*dz; mu=mu+fac*dm
        if verbose: print(it,nd,np.abs(res).max(),mu)
        if nd<tol or (it>5 and nd<1e-9 and fac==1. and nd>0.3*prev): break
        prev=nd
    else: raise RuntimeError('no convergence')
    f,J,g,_=M.rhs(z); zm=(z[:-1]+z[1:])/2+h/8*(f[:-1]-f[1:]); fm=M.rhs(zm)[0]
    q=lambda z,f:(z[:,n:]*f[:,:n]).sum(1)
    S=np.sum(h[:,0]/6*(q(z[:-1],f[:-1])+4*q(zm,fm)+q(z[1:],f[1:])))
    S+=0.5*z[0,n:]@(z[0,:n]-M.ys) - 0.5*(z[-1,n:]+M.th)@z[-1,:n]
    return z,mu,S
def rates(M):
    w=[np.linalg.eigvals(M.rhs(a[None])[1][0]).real for a in (M.zL,M.zR)]
    return [np.abs(x).min() for x in w]
def guess(M,t):   # leading-order path for small eps, scaled to the end points
    e=M.b-1; r=2*M.m/(M.m+1)*e; u=1/(1+np.exp(np.clip(r*t,-700,700)))[:,None]
    return np.concatenate([M.ys*u,M.th*(1-u)],1)
def grid(M,K,tol=1e-14):
    r1,r2=rates(M); T=[np.log(1/tol)/2/r1,np.log(1/tol)/2/r2]   # quadratic error at the ends
    return np.concatenate([np.linspace(-T[0],0,K//2+1),np.linspace(0,T[1],K//2+1)[1:]])
def interp(t0,z0,t1):
    return np.stack([np.interp(t1,t0,z0[:,j]) for j in range(z0.shape[1])],1)
class Solver:
    # continuation from beta=1.1 & homogeneous-like start
    def __init__(s): s.last=None
    def solve(s,b,f,L,m,K=1024,start=None,verbose=False):
        M=Model(b,f,L,m); t=grid(M,K)
        if start is None: z=guess(M,t)
        else:
            M0,t0,z0=start; c0=rates(M0);c1=rates(M)
            tt=np.where(t<0,t*c1[0]/c0[0],t*c1[1]/c0[1]); w=interp(t0,z0,tt); n=M.n
            z=np.concatenate([w[:,:n]*M.ys/M0.ys,w[:,n:]*M.th/M0.th],1)
        z,mu,S=newton(M,t,z,verbose=verbose)
        return M,t,z,mu,S
def run(b,f,L,m,K=1024,path=(1.1,1.3,1.6,2,2.5,3,4,5,6.5,8,10,13,16,20),verbose=False):
    sv=Solver(); st=None
    for bb in [q for q in path if q<b]+[b]:
        M,t,z,mu,S=sv.solve(bb,f,L,m,256,st,verbose); st=(M,t,z)
    out=[]
    for KK in (K//2,K):
        M,t,z,mu,S=sv.solve(b,f,L,m,KK,st,verbose); st=(M,t,z); out.append(S)
    return M,t,z,mu,out
if __name__=='__main__':
    import time
    for args in ((3,(.5,.5),(1,1),2),(3,(.5,.5),(.2,1.8),1),(3,(.5,.5),(.2,1.8),2),(10,(.5,.5),(.2,1.8),1),(10,(.5,.5),(.2,1.8),2)):
        t0=time.time(); M,t,z,mu,o=run(*args); R=o[1]+(o[1]-o[0])/15
        print(args,'action',o,'Rich %.12f'%R,'formula A %.12f'%M.A,'diff %.3e'%(R-M.A),'mu %.1e'%mu,'%.1fs'%(time.time()-t0),flush=True)
