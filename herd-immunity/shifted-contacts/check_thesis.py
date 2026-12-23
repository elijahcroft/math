# The conjecture exactly as in the thesis (Section 6.2.1), 110-digit decimals. Separate from core.py.
# E[T]=1; first epidemics E_n(k lG, lL) and E_n(k lG, L(k) lL), L(k)=1+lG(1-k)/(lL(n-1)); second epidemic E_n(lG,lL).
from decimal import Decimal as D, getcontext
from math import comb
import random,sys,time
getcontext().prec=110
def mk(law):
    c={}
    def phi(x):
        if x not in c: c[x]=sum(p*(-x*t).exp() for t,p in law)
        return c[x]
    return phi
def mus(phi,lL,n):   # mean outbreak size in a household of k, one starter, via triangular equations for k-1 others
    out=[D(0)]
    for k in range(1,n+1):
        N=k-1; P=[]
        # sum_{v<=j} C(N-v,j-v) P_v / phi((N-j) lL)^(v+1) = C(N,j)
        for j in range(N+1):
            f=phi((N-j)*lL); P.append((comb(N,j)-sum(comb(N-v,j-v)*P[v]/f**(v+1) for v in range(j)))*f**(j+1))
        out.append(1+sum(v*p for v,p in enumerate(P)))
    return out
def PD(phi,b,n,pi):
    P=[]
    for j in range(n+1):
        f=phi((n-j)*b); g=pi**(n-j)
        P.append((comb(n,j)-sum(comb(n-v,j-v)*P[v]/(f**v*g) for v in range(j)))*f**j*g)
    return P
def final(phi,b,n,lGk,it=130):  # largest z with z = E[V]/n , pi=exp(-lGk z)
    g=lambda z: sum(v*p for v,p in enumerate(PD(phi,b,n,(-lGk*z).exp())))/n - z
    lo,hi=D(0),D(1)          # g>0 just above 0 iff supercritical, g(1)<0, z->E V/n concave
    if g(D(10)**-12)<=0: return D(0)
    lo=D(10)**-12
    for _ in range(it):
        mid=(lo+hi)/2
        if g(mid)>0: lo=mid
        else: hi=mid
    return lo
def level(phi,n,lG,lL,mode,mu,it=60,fin=100):
    def st(k):
        b=lL if mode=='a' else lL+lG*(1-k)/(n-1)
        z=final(phi,b,n,k*lG,fin); P=PD(phi,b,n,(-k*lG*z).exp())
        return lG*sum((1-D(v)/n)*P[v]*mu[n-v] for v in range(n+1)),z
    lo,hi=D(0),D(1)
    for _ in range(it):
        k=(lo+hi)/2
        if st(k)[0]>1: lo=k
        else: hi=k
    return hi,st(hi)[1]
if __name__=='__main__':
    random.seed(int(sys.argv[1])); T=time.time(); c=0; m=None
    while time.time()-T<float(sys.argv[2]):
        n=random.choice([2,3,3,4,4,5,6,7]) ; lL=D(random.choice(['0.01','0.1','0.3','1','3']))
        kind=random.choice(['const','two','super','three'])
        law={'const':[(D(1),D(1))],'two':[(D('0.5'),D('0.5')),(D('1.5'),D('0.5'))],'super':[(D(0),D('0.98')),(D(50),D('0.02'))],
             'three':[(D('0.1'),D('0.6')),(D(1),D('0.34')),(D(10),D('0.06'))]}[kind]
        phi=mk(law); mu=mus(phi,lL,n); R=D(random.choice(['1.05','1.5','2','4','8'])); lG=R/mu[n]
        ka,za=level(phi,n,lG,lL,'a',mu); kb,zb=level(phi,n,lG,lL,'b',mu)
        if abs(zb-za)<D(10)**-14:                                  # too close for this accuracy (kappa to 2^-60): solve again to about 10^-78
            ka,za=level(phi,n,lG,lL,'a',mu,260,300); kb,zb=level(phi,n,lG,lL,'b',mu,260,300); print('close case, solved again: gap %.3e'%(zb-za),end='  ')
        ok=zb-za>D(10)**-75 if abs(zb-za)<D(10)**-14 else zb>za; c+=1
        if m is None or zb-za<m[0]: m=(zb-za,n,kind,str(lL),str(R))
        if c<=12 or not ok: print(n,kind,'lL',lL,'R*',R,'kappa a,b %.6f %.6f'%(ka,kb),'h~D %.8f h^D %.8f'%(za,zb),'OK' if ok else 'VIOLATION',flush=True)
    print(c,'cases, smallest gap',float(m[0]),m[1:])
