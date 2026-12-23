"""Rigorous comparison of E[W] for two M/G/2 queues over a whole interval of arrival rates (exact integer arithmetic).
kappa=1/lambda.  Normalised Poisson certificate  ht(v,d;kappa), polynomial in kappa, tail  ht(M,d)+kappa(v^2-M^2)+(kappa d+beta(d))(v-M).
 R = -kappa*(ht_v if v>0 else ht_d) + sum_s w_s ht(arr_s) - ht + kappa*((2kappa-m1) v - C)
 stationarity gives (2kappa-m1) E[W] = C + E[R]/kappa ,  so  Rlo<=R<=Rhi everywhere bounds E[W]."""
from fractions import Fraction as Q
from math import comb,lcm
import numpy as np,time,sys
import verify as vf
from verify import ND,P,X,VI,DV,B1,DB1,B2,DB2,TT,inv,ints
import pois
node=lambda K:(K//P)+X[K%P]
def residual(at,W,DW,kn,kd,m1n,m1d,M,H,G,c):
    """H: integer nodal array (scale G) on [0,(M+B+2)P] x [0,BP], kappa=kn/kd, c integer (scale G).
    returns list of (tag, integer Bernstein array, scale) of R; checks v-independence for v>=M."""
    B=max(at); Nc=M+1; Ncv=(H.shape[0]-1)//P; C=np.empty((Ncv,B,P+1,P+1),dtype=object)
    for i in range(Ncv):
        for j in range(B): C[i,j]=VI.dot(H[i*P:i*P+P+1,j*P:j*P+P+1]).dot(VI.T)
    # common scale S = G*DV^2*DW*kd^2*m1d
    f=kd*kd*m1d; S=G*DV*DV*DW*f
    kk=kn*kd*m1d*DW                                  # kappa * DW*f
    lin=Q(kn,kd)*(2*Q(kn,kd)-Q(m1n,m1d))*S; assert lin.denominator==1; lin=int(lin)
    con=int(Q(kn,kd)*Q(c,G)*S); assert Q(kn,kd)*Q(c,G)*S==con
    def z(sh): a=np.empty(sh,dtype=object); a[...]=0; return a
    for j in range(B):
        base=z((Nc,P+1,2*P+1)); Cj=C[:Nc,j]
        for m in range(P+1):
            base[:,m,:P+1]-=DW*f*Cj[:,m]
            if m<P: base[:,m,:P+1]-=kk*(m+1)*Cj[:,m+1]
        for a,x in zip(at,W):
            if a<=j: base[:,:,:P+1]+=x*f*C[a:a+Nc,j-a]
        base[:,0,0]+=np.array([i*lin-con for i in range(Nc)],dtype=object); base[:,1,0]+=lin
        for e in (0,1):
            R=base.copy()
            for a,x in zip(at,W):
                if a>j: R+=x*f*C[j+e:j+e+Nc,a-j-1].reshape(Nc,-1).dot(TT[e]).reshape(Nc,P+1,2*P+1)
            assert all(y==0 for y in R[M,1:].ravel()), 'tail not v-independent'
            Z=np.array([B1.dot(R[i]).dot(B2.T) for i in range(Nc)],dtype=object)
            yield ('in%d_%d'%(j,e),Z[:M],S*DB1*DB2); yield ('tail%d_%d'%(j,e),Z[M],S*DB1*DB2)
        r=z(2*P+1); c0=C[0,j][0]                                  # v=0 edge, d=j+eta
        for n in range(P+1):
            r[n]-=DW*f*c0[n]
            if n<P: r[n]-=kk*(n+1)*c0[n+1]
        for a,x in zip(at,W):
            if a<=j: r[:P+1]+=x*f*C[a,j-a][0]
            else: r+=x*f*C[j,a-j-1].reshape(1,-1).dot(TT[0]).reshape(P+1,2*P+1)[0]
        r[0]-=con; yield ('edge%d'%j,B2.dot(r),S*DB2)
    e0=sum(x*(H[0,a*P]-H[0,0]) for a,x in zip(at,W))*f*DV*DV-con; yield ('empty',np.array([e0],dtype=object),S)
def one(at,w,ks,mus,M,bits=40):
    """certificate over the kappa interval.  ks: (kmid,khalf) rationals; mus: interpolation nodes in [-1,1] (rational)."""
    B=max(at); m1=sum(a*x for a,x in zip(at,w)); assert sum(w)==1; DW=1
    for x in w: DW=lcm(DW,x.denominator)
    W=[int(x*DW) for x in w]; K=len(mus)-1; km,kh=ks; kap=[km+kh*m for m in mus]; assert all(2*k>m1 for k in kap) and 2*(km-kh)>m1
    sols=[pois.solve(at,w,1/k,M) for k in kap]
    nv=M*P+1; NV=(M+B+2)*P+1; nd=B*P+1; cls=lambda J:min(J%P,(-J)%P)
    base=[]  # exact dyadic data at the interpolation nodes: H (v<=M), beta, C
    for k,s in zip(kap,sols):
        nf=float(2*k-m1); sc=2.0**bits
        Hd=np.array([[int(round(x*nf*sc)) for x in row] for row in s['H']],dtype=object); bd=[int(round(x*nf*sc)) for x in s['beta']]; cd=int(round(s['c']*nf*sc)); base.append((Hd,bd,cd))
    taus=list(mus)+([Q(1)] if Q(1) not in mus else [Q(1,2)]) if K>0 else [mus[0]]
    ell=[[None]*len(mus) for _ in taus]
    for a,t in enumerate(taus):
        for l,ml in enumerate(mus):
            p=Q(1)
            for n,mn in enumerate(mus):
                if n!=l: p*=(t-mn)/(ml-mn)
            ell[a][l]=p
    res=[]
    for a,t in enumerate(taus):
        k=km+kh*t; dl=1
        for p in ell[a]: dl=lcm(dl,p.denominator)
        G=2**bits*dl*ND*ND*k.denominator; g=ND*ND*k.denominator; L=[int(p*dl) for p in ell[a]]
        H=np.empty((NV,nd),dtype=object); H[:nv]=sum(l*b[0] for l,b in zip(L,base))*g
        bt=[sum(l*b[1][q] for l,b in zip(L,base))*g for q in range(P//2+1)]; c=sum(l*b[2] for l,b in zip(L,base))*g
        dns=[node(J) for J in range(nd)]
        for I in range(nv,NV):
            v=node(I); q0=G*k*(v*v-M*M); dv=v-M
            for J in range(nd):
                x=q0+(G*k*dns[J]+bt[cls(J)])*dv; assert x.denominator==1; H[I,J]=H[M*P,J]+int(x)
        res.append(residual(at,W,DW,k.numerator,k.denominator,m1.numerator,m1.denominator,M,H,G,c))
    # Bernstein in t=(mu+1)/2 of degree len(taus)-1 from the values at taus
    n=len(taus)-1
    Wm=inv([[Q(comb(n,i))*((1+t)/2)**i*((1-t)/2)**(n-i) for i in range(n+1)] for t in taus])
    rep={}; nmu=n+1; cell_lo=[None]*M; cell_hi=[None]*M; core=[Q(0),Q(0)]; tl=[Q(0),Q(0)]
    dm=1
    for row in Wm:
        for x in row: dm=lcm(dm,x.denominator)
    WI=[[int(x*dm) for x in row] for row in Wm]
    for part in zip(*res):                       # generators: one block at a time, all kappa nodes
        assert len(set(z[0] for z in part))==1
        tag=part[0][0].split('_')[0].rstrip('0123456789'); D=1
        for z in part: D=lcm(D,z[2])
        vals=[z[1]*(D//z[2]) for z in part]; Zs=[sum(WI[i][l]*vals[l] for l in range(nmu)) for i in range(nmu)]
        if tag=='in':
            mn=np.min(np.array([np.min(Z.reshape(M,-1),axis=1) for Z in Zs],dtype=object),axis=0); mx=np.max(np.array([np.max(Z.reshape(M,-1),axis=1) for Z in Zs],dtype=object),axis=0)
            for i in range(M):
                u,v=Q(int(mn[i]),D*dm),Q(int(mx[i]),D*dm); cell_lo[i]=u if cell_lo[i] is None else min(cell_lo[i],u); cell_hi[i]=v if cell_hi[i] is None else max(cell_hi[i],v)
        else:
            u,v=Q(int(min(min(Z.ravel()) for Z in Zs)),D*dm),Q(int(max(max(Z.ravel()) for Z in Zs)),D*dm); t=tl if tag=='tail' else core; t[0]=min(t[0],u); t[1]=max(t[1],v)
    # exponential bound P(v>=x)<=rr^(-2x) (single-server domination + Lundberg), needs lam*m1<1 and lam*(sum w rr^a-1)<=2(rr-1)/(rr+1)<=log rr
    lamb=1/(km-kh); rr=Q(1)
    for num in range(65,200):
        x=Q(num,64)
        if lamb*(sum(p*x**z for z,p in zip(at,w))-1)<=2*(x-1)/(x+1): rr=x
        else: break
    wt=[rr**(-2*i) for i in range(M+1)]
    def total(side,cells,t0,c0): # bound of E[R^+] (side=1) or E[R^-] ; best split point
        vals=[max(Q(0),side*x) for x in cells]; best=None; pre=max(Q(0),side*c0); suf=[Q(0)]*(M+1); suf[M]=max(Q(0),side*t0)*wt[M]
        for i in range(M-1,-1,-1): suf[i]=suf[i+1]+vals[i]*wt[i]
        cur=pre
        for m in range(M+1):
            if rr==1 and m<M: cur=max(cur,vals[m]); continue
            z=(max(cur,max(Q(0),side*t0)) if rr==1 else cur+suf[m]); best=z if best is None or z<best else best
            if m<M: cur=max(cur,vals[m])
        return best
    hi=total(1,cell_hi,tl[1],core[1]); lo=-total(-1,cell_lo,tl[0],core[0])
    rep=dict(core='%.1e'%max(-core[0],core[1]),cell0='%.1e'%max(-min(cell_lo[:M//2]),max(cell_hi[:M//2])),tail='%.1e'%max(-tl[0],tl[1]),rr=float(rr),used='%.1e'%max(hi,-lo))
    Cv=[Q(b[2],2**bits) for b in base]
    return dict(lo=lo,hi=hi,C=Cv,m1=m1,rep=rep,cs=[s['c'] for s in sols])
def compare(F,D,la,lb,M,mus=(Q(-7,8),Q(0),Q(7,8)),verbose=True):
    """True iff proved: E[W_F]>E[W_D] for every load (=lambda*m1/2) in [la,lb].  Returns the certified relative margin info."""
    m1=sum(a*x for a,x in F); assert m1==sum(a*x for a,x in D)
    ka,kb=m1/(2*lb),m1/(2*la); km,kh=(ka+kb)/2,(kb-ka)/2
    if la==lb: mus=(Q(0),)
    r=[one([a for a,_ in X_],[x for _,x in X_],(km,kh),mus,M) for X_ in (F,D)]
    diff=[a-b for a,b in zip(r[0]['C'],r[1]['C'])]; K=len(mus)-1
    if K: Wm=inv([[Q(comb(K,i))*((1+t)/2)**i*((1-t)/2)**(K-i) for i in range(K+1)] for t in mus]); dmin=min(sum(Wm[i][l]*diff[l] for l in range(K+1)) for i in range(K+1))
    else: dmin=diff[0]
    err=(max(r[1]['hi'],0)-min(r[0]['lo'],0))/ka
    return dmin>err,float(dmin),float(err),r
if __name__=='__main__':
    F=[(3,Q(3,8)),(5,Q(9,16)),(9,Q(1,16))]; D=[(0,Q(1,64)),(4,Q(27,32)),(8,Q(9,64))]
    for la,lb,M in ((Q(1,2),Q(1,2),100),(Q(48,100),Q(52,100),100),(Q(1,2),Q(6,10),100)):
        t=time.time(); ok,dm,er,r=compare(F,D,la,lb,M); print(la,lb,ok,'min diff',dm,'err',er,r[0]['rep'],r[1]['rep'],round(time.time()-t,1),'s',flush=True)
