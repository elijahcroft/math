# Wu-Bui-Johari 2012: two classes, mu=1, loads r1,r2, priorities b1=1,b2=x. price t^alpha * P
import numpy as np
def W(r,b):
    K=len(r);A=np.zeros((K,K))
    for k in range(K):
        A[k,k]+=1
        for i in range(K):
            g=r[i]*b[i]/(b[i]+b[k]);A[k,k]-=g;A[k,i]-=g
    return np.linalg.solve(A,np.ones(K))
def V(t,r,b,w):
    U0=1/(1-sum(ri*bi/(bi+t) for ri,bi in zip(r,b)))
    return U0*(1+sum(ri*wi*bi/(bi+t) for ri,bi,wi in zip(r,b,w)))
def D(k,r,b,w): # -b_k V'(b_k), analytic
    t=b[k];g=1-sum(ri*bi/(bi+t) for ri,bi in zip(r,b));f=1+sum(ri*wi*bi/(bi+t) for ri,bi,wi in zip(r,b,w))
    fp=-sum(ri*wi*bi/(bi+t)**2 for ri,bi,wi in zip(r,b,w));gp=sum(ri*bi/(bi+t)**2 for ri,bi in zip(r,b))
    return -t*(fp*g-f*gp)/g**2
Z=np.concatenate([[1e-12],np.exp(np.linspace(-14,14,4001))])
def scan(r,al,xs):
    out=[]
    for x in xs:
        b=[1.,x];w=W(r,b);d=[D(0,r,b,w),D(1,r,b,w)];s=x**al*d[0]/d[1]
        reg=[]
        for k in(0,1):
            t=Z*b[k];c=V(t,r,b,w)-V(b[k],r,b,w)+d[k]/al*(Z**al-1);j=c.argmin();reg.append((c[j],Z[j]))
        out.append((x,s,reg[0][0],reg[1][0],reg[1][1],reg[0][1]))
    return out
if __name__=="__main__":
    for al in(.5,.7,.9):
        for r in((.3,.03),(.1,.02),(.5,.1),(.45,.45),(.1,.3)):
            xs=np.exp(np.linspace(-12,0,1500))
            o=scan(r,al,xs);ok=[(a[0],a[1]) for a in o if a[2]>-1e-12 and a[3]>-1e-12]
            # intervals of x that are equilibria
            iv=[];prev=None
            for a in o:
                g=a[2]>-1e-10 and a[3]>-1e-10
                if g and prev is None: st=a
                if not g and prev is not None: iv.append((st[0],prev[0],st[1],prev[1]))
                prev=a if g else None
            if prev is not None: iv.append((st[0],prev[0],st[1],prev[1]))
            print(al,r,'equilibrium x-intervals (x_lo,x_hi,s_lo,s_hi):',[tuple(float('%.5g'%v) for v in q) for q in iv])
