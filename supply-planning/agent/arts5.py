# well-conditioned: accepting earns ce instead of rejecting costing ce (same optimal policy, same x-differences of V)
import numpy as np, sys, time, itertools
class T:
    def __init__(s,M,K):
        s.M,s.K=M,K; s.S=[(a,b,y) for y in range(K) for a in range(M+1) for b in range(M+1-a)]; s.idx={t:k for k,t in enumerate(s.S)}
        s.A=np.array([t[0] for t in s.S]); s.B=np.array([t[1] for t in s.S]); s.Y=np.array([t[2] for t in s.S]); s.n=s.A+s.B
        g=lambda f: np.array([s.idx.get(f(*t),-1) for t in s.S])
        s.up=g(lambda a,b,y:(a+1,b,y)); s.mv=g(lambda a,b,y:(a-1,b+1,y)); s.dp=g(lambda a,b,y:(a,b-1,y))
        s.env=[g(lambda a,b,y,z=z:(a,b,z)) for z in range(K)]
        tr=[t for t in s.S if t[0]+t[1]+2<=M]; ix=lambda da,db: np.array([s.idx[(a+da,b+db,y)] for a,b,y in tr])
        s.tr=tr; s.i20,s.i01,s.i10,s.i11,s.i02=ix(2,0),ix(0,1),ix(1,0),ix(1,1),ix(0,2)
    def solve(s,mu,lam,q,cost,ce,alpha,maxit=60):
        N=len(s.S); I=np.arange(N); Q0=np.zeros((N,N)); lm=np.array(lam)[s.Y]; r=np.array(cost)[s.n] if np.ndim(cost)==1 else np.array(cost)[s.n,s.Y]
        Q0[I,I]+=alpha; J=s.A>0; Q0[I[J],I[J]]+=mu[0]*s.A[J]; Q0[I[J],s.mv[J]]-=mu[0]*s.A[J]
        J=s.B>0; Q0[I[J],I[J]]+=mu[1]*s.B[J]; Q0[I[J],s.dp[J]]-=mu[1]*s.B[J]
        for z in range(s.K):
            w=np.array([0 if y==z else q[y][z] for y in s.Y]); J=w>0; Q0[I[J],I[J]]+=w[J]; Q0[I[J],s.env[z][J]]-=w[J]
        acc=s.up>=0
        for it in range(maxit):
            Q=Q0.copy(); J=I[acc]; Q[J,J]+=lm[J]; Q[J,s.up[J]]-=lm[J]
            V=np.linalg.solve(Q,r-np.where(acc,lm*ce,0)); D=np.where(s.up>=0,V[s.up]-V,np.inf)
            new=np.where(np.abs(D-ce)<1e-10,acc,D<ce)&(s.up>=0)
            if (new==acc).all(): return V,acc,D
            acc=new
        return V,acc,D
    def P(s,V):
        return V[s.i20]+V[s.i01]-V[s.i10]-V[s.i11], V[s.i11]+V[s.i01]-V[s.i10]-V[s.i02]
if __name__=="__main__":
    t=T(14,2)
    for q01,q10,l1,mu2,s in ((1,3,300,.05,3),(1,3,300,.3,3),(1,3,300,1.,3),(1,3,300,3.,3),(.3,3,300,1.,3)):
        mu=[1.,mu2]; al=.01; EL=(1-np.prod([u/(u+al) for u in mu]))/al; ce=.4*EL
        V,acc,D=t.solve(mu,[1e-3,l1],[[0,q01],[q10,0]],[max(0,x-s) for x in range(15)],ce,al)
        p1,p2=t.P(V)
        print('mu2',mu2,'maxV',abs(V).max(),'top',max(t.n[acc]))
        for y in (0,1):
            for nm,p in (('P1',p1),('P2',p2)):
                print(' y',y,nm,[[float('%.2g'%(p[t.tr.index((a,b,y))]/ce)) for b in range(5)] for a in range(3)])
