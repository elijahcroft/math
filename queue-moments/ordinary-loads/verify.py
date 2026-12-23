"""Exact verification (Python integers/Fractions only) of a Poisson-equation certificate.
Given rational nodal values of h, returns exact rationals lo<=hi with  lo <= r(v,d) <= hi on the WHOLE state space, where
 r = L h + v - c ;  L h = -h_v (v>0) or -h_d (v=0,d>0) or 0 (0,0)  + lam*sum_s w_s [h(arr_s)-h],
 arr_s(v,d) = (v+s,d-s) if s<=d, (v+d,s-d) if s>d.   Hence  c+lo <= E[W] <= c+hi."""
from fractions import Fraction as Q
from math import comb,lcm
import numpy as np
from pois import P,X,ND
def inv(M):
    n=len(M); A=[list(map(Q,r))+[Q(int(i==j)) for j in range(n)] for i,r in enumerate(M)]
    for c in range(n):
        p=next(r for r in range(c,n) if A[r][c]!=0); A[c],A[p]=A[p],A[c]; f=A[c][c]; A[c]=[x/f for x in A[c]]
        for r in range(n):
            if r!=c and A[r][c]!=0: g=A[r][c]; A[r]=[x-g*y for x,y in zip(A[r],A[c])]
    return [r[n:] for r in A]
def ints(M): # rational matrix -> (integer object matrix, denominator)
    d=1
    for r in M:
        for x in r: d=lcm(d,Q(x).denominator)
    return np.array([[int(Q(x)*d) for x in r] for r in M],dtype=object),d
VI,DV=ints(inv([[x**k for k in range(P+1)] for x in X]))
def bern(deg): return ints([[Q(comb(k,m),comb(deg,m)) if m<=k else Q(0) for m in range(deg+1)] for k in range(deg+1)])
B1,DB1=bern(P); B2,DB2=bern(2*P)
def Tmap(e): # (xi+eta-e)^m (1-eta)^n -> array T[m][n][a][b] coefficient of xi^a eta^b
    T=np.zeros((P+1,P+1,P+1,2*P+1),dtype=object); T[...]=0
    for m in range(P+1):
        for n in range(P+1):
            for a in range(m+1):                    # xi^a (eta-e)^(m-a)
                for b in range(m-a+1):
                    c0=comb(m,a)*comb(m-a,b)*(-e)**(m-a-b)
                    if c0==0: continue
                    for q in range(n+1): T[m,n,a,b+q]+=c0*comb(n,q)*(-1)**q
    return T.reshape((P+1)**2,(P+1)*(2*P+1))
TT=[Tmap(0),Tmap(1)]
def dyad(x,bits=44): return int(round(float(x)*2.0**bits))
def verify(at,w,lam,M,Hf,betaf,cf,bits=44,want_int=False):
    B=max(at); lam=Q(lam); m1=sum(a*x for a,x in zip(at,w)); assert sum(w)==1 and lam*m1<2; A=1/(2-lam*m1)
    SC=2**bits*ND*ND*A.denominator; f=SC//2**bits
    nd=B*P+1; NV=(M+B+1)*P+1
    node=lambda K:(K//P)+X[K%P]
    beta=[dyad(b,bits) for b in betaf]; cls=lambda K:min(K%P,(-K)%P)
    H=np.empty((NV,nd),dtype=object)
    for I in range(M*P+1):
        for J in range(nd): H[I,J]=dyad(Hf[I,J],bits)*f
    for I in range(M*P+1,NV):
        v=node(I)
        for J in range(nd):
            x=H[M*P,J]+SC*(A*(v*v-M*M)+A*node(J)*(v-M))+beta[cls(J)]*f*(v-M); assert x.denominator==1; H[I,J]=int(x)
    c=dyad(cf,bits)*f
    # monomial coefficients on every cell, scale SC*DV^2 =: S1
    S1=SC*DV*DV; Ncv=M+B+1
    C=np.empty((Ncv,B,P+1,P+1),dtype=object)
    for i in range(Ncv):
        for j in range(B): C[i,j]=VI.dot(H[i*P:i*P+P+1,j*P:j*P+P+1]).dot(VI.T)
    lw=[lam*x for x in w]; DL=lam.denominator
    for x in lw: DL=lcm(DL,x.denominator)
    LW=[int(x*DL) for x in lw]; LAM=int(lam*DL)       # everything times S2=S1*DL
    lo=None;hi=None; where=None
    def upd(arr,scale,tag):
        nonlocal lo,hi,where
        a=Q(int(min(arr.ravel())),scale); b=Q(int(max(arr.ravel())),scale); rep.setdefault(tag[0],[a,b]); rep[tag[0]][0]=min(rep[tag[0]][0],a); rep[tag[0]][1]=max(rep[tag[0]][1],b)
        lo=a if lo is None or a<lo else lo; hi=b if hi is None or b>hi else hi
    rep={}
    # interior cells v in [i,i+1], i<M, d in [j,j+1]; two polynomials (xi+eta<=1, >=1), each bounded on the whole square
    for j in range(B):
        base=np.empty((M,P+1,2*P+1),dtype=object); base[...]=0
        Cj=C[:M,j]
        for m in range(P+1):
            base[:,m,:P+1]-=LAM*Cj[:,m]
            if m<P: base[:,m,:P+1]-=DL*(m+1)*Cj[:,m+1]
        for a,x in zip(at,LW):
            if a<=j: base[:,:,:P+1]+=x*C[a:a+M,j-a]
        base[:,0,0]+=np.array([i*S1*DL for i in range(M)],dtype=object)-c*DV*DV*DL
        base[:,1,0]+=S1*DL
        for e in (0,1):
            R=base.copy()
            for a,x in zip(at,LW):
                if a>j: R+=x*C[j+e:j+e+M,a-j-1].reshape(M,-1).dot(TT[e]).reshape(M,P+1,2*P+1)
            Z=np.einsum('ab,ibc->iac',B1,R,optimize=False) if False else np.array([B1.dot(R[i]).dot(B2.T) for i in range(M)],dtype=object)
            upd(Z,S1*DL*DB1*DB2,('interior',))
            if not any(a>j for a in at): break
    # boundary v=0, d in [j,j+1]
    for j in range(B):
        r=np.array([0]*(2*P+1),dtype=object); c0=C[0,j][0]          # xi=0
        for n in range(P+1):
            r[n]-=LAM*c0[n]
            if n<P: r[n]-=DL*(n+1)*c0[n+1]
        for a,x in zip(at,LW):
            if a<=j: r[:P+1]+=x*C[a,j-a][0]
            else: r+=x*C[j,a-j-1].reshape(1,-1).dot(TT[0]).reshape(P+1,2*P+1)[0]
        r[0]-=c*DV*DV*DL
        upd(B2.dot(r),S1*DL*DB2,('edge',))
    z=sum(x*(H[0,a*P]-H[0,0]) for a,x in zip(at,LW))-c*DL; upd(np.array([z],dtype=object),SC*DL,('empty',))
    # tail v>=M: r does not depend on v.  Fractions, polynomials in eta (lists)
    def pm(p,q):
        o=[Q(0)]*(len(p)+len(q)-1)
        for i,x in enumerate(p):
            for k,y in enumerate(q): o[i+k]+=x*y
        return o
    def pa(*ps):
        n=max(map(len,ps)); return [sum((p[i] for p in ps if i<len(p)),Q(0)) for i in range(n)]
    def flip(p): # eta->1-eta
        o=[Q(0)]
        for x in reversed(p): o=pa(pm(o,[Q(1),Q(-1)]),[x])
        return o
    VIq=inv([[x**k for k in range(P+1)] for x in X]); nod=lambda vals:[sum(VIq[k][a]*vals[a] for a in range(P+1)) for k in range(P+1)]
    bp=nod([Q(beta[cls(b)],2**bits) for b in range(P+1)])
    Cd=[]  # C(d)=h(M,d)-A M^2-(A d+beta)M on cell j
    for j in range(B): Cd.append(pa(nod([Q(H[M*P,j*P+b],SC) for b in range(P+1)]),[-A*M*M-A*j*M,-A*M],[-M*x for x in bp]))
    for j in range(B):
        d=[Q(j),Q(1)]; r=pa([-A*x for x in d],[-x for x in bp],[-lam*x for x in Cd[j]],[-Q(c,SC)])
        for a,x in zip(at,lw):
            if a<=j: t=pa([A*a*a],pm([A*a],[Q(j-a),Q(1)]),[a*y for y in bp],Cd[j-a])
            else:
                dd=[Q(a-j),Q(-1)]; t=pa([A*y for y in pm(d,d)],[A*y for y in pm(d,dd)],pm(d,bp),flip(Cd[a-j-1]))
            r=pa(r,[x*y for y in t])
        n=len(r)-1; bb=[sum(Q(comb(k,m),comb(n,m))*r[m] for m in range(k+1)) for k in range(n+1)]
        a0,b0=min(bb),max(bb); rep.setdefault('tail',[a0,b0]); rep['tail'][0]=min(rep['tail'][0],a0); rep['tail'][1]=max(rep['tail'][1],b0); lo=min(lo,a0); hi=max(hi,b0)
    cq=Q(c,SC); return cq+lo,cq+hi,{k:(float(a),float(b)) for k,(a,b) in rep.items()}
if __name__=='__main__':
    import time
    from pois import solve
    ex={'F':([3,5,9],[Q(3,8),Q(9,16),Q(1,16)]),'D':([0,4,8],[Q(1,64),Q(27,32),Q(9,64)])}
    for lam in (Q(2,9),):
        for M in (40,80):
            for nm,(a,w) in ex.items():
                r=solve(a,w,lam,M); t=time.time(); lo,hi,rep=verify(a,w,lam,M,r['H'],r['beta'],r['c']); print(nm,'M',M,'E W in [%.9f, %.9f]'%(lo,hi),rep,round(time.time()-t,1),'s',flush=True)
