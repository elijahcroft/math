"""Exact certificate, long-run AVERAGE cost. m=2, mu1=mu2=1, constant lam, c(n)=2(n-39)^+ + (n-50)^+ , ce=4.0402.
W (relative values) and G (gain) are rationals; r = residual of the optimality equation; f = certified upper bound of the mean
hitting time of state z under the policy pi_W.  |r|<=eps => |h_pi(x)-h_pi(z)-(W(x)-W(z))| <= 2 eps f(x), h_pi = exact relative value of pi_W.
If every decision of pi_W is strict by more than the error, h_pi solves the optimality equation, so h_pi is THE optimal relative value."""
from fractions import Fraction as Fr
import numpy as np, sys
def run(lam,cf,ce,M,states,SH=70):
    n1=M+3;a=np.arange(n1)[:,None]*np.ones((1,n1));b=a.T;L=(a+b).astype(int);ins=L<=M;acc=L<M
    C=np.where(ins,[[float(cf(min(int(l),M))) for l in row] for row in L],0.)
    def shifts(V): return np.roll(V,-1,0),np.roll(np.roll(V,1,0),-1,1),np.roll(V,1,1)
    V=np.zeros((n1,n1));R=float(lam)+M
    for n in range(20000):
        u,s1,s2=shifts(V);r=(C+float(lam)*np.where(acc,np.minimum(float(ce),u-V),float(ce))+a*(s1-V)+b*(s2-V))*ins
        g=r[0,0];V=(V+(r-g)/R)*ins
        if n%100==0 and np.abs((r-g)*ins).max()<3e-12: break
    D=1<<SH;fr=lambda v:Fr(int(Fr(float(v))*D),D)
    W={(x,y):fr(V[x,y]) for x in range(M+1) for y in range(M+1-x)};G=fr(g)
    eps=Fr(0);pol={}
    def gen(F,x,y,p):
        w=F[x,y];r=Fr(0)
        if p: r+=lam*(F[x+1,y]-w)
        if x: r+=x*(F[x-1,y+1]-w)
        if y: r+=y*(F[x,y-1]-w)
        return r
    for (x,y),w in W.items():
        p=x+y<M and W[x+1,y]-w<ce; pol[x,y]=p
        r=cf(x+y)-G+gen(W,x,y,p)+(0 if p else lam*ce); eps=max(eps,abs(r))
    # hitting times of z under pi_W (float solve by iteration, then exact check of  gen f <= -1  off z, f>=0, f(z)=0)
    z=(int(lam),int(lam)) if 2*lam<M else (M//4,M//4)
    P=np.zeros((n1,n1),bool)
    for k,p in pol.items(): P[k]=p
    f=np.zeros((n1,n1))
    for n in range(400000):
        u,s1,s2=shifts(f);r=(1+float(lam)*P*(u-f)+a*(s1-f)+b*(s2-f))*ins;r[z]=0;f=f+r/R
        if n%500==0 and np.abs(r).max()<1e-3: break
    f=f*1.01; f[z]=0
    Fh={(x,y):fr(f[x,y]) for (x,y) in W}
    assert Fh[z]==0 and min(Fh.values())>=0
    bad=max(gen(Fh,x,y,pol[x,y]) for (x,y) in W if (x,y)!=z); assert bad<=-1,(float(bad))
    H=max(Fh.values()); err=2*eps*2*H   # error of any difference h(x)-h(y)
    print('states',len(W),'gain',float(G),'eps',float(eps),'max mean hitting time of',z,'<=',float(H),' error of D1h <=',float(err))
    strict=all(abs(W[x+1,y]-W[x,y]-ce)>err for (x,y) in W if x+y<M)
    print('every decision strict beyond the error (=> pi_W optimal, W = h up to the error):',strict)
    sl=cf(M)-cf(M-1);wm=ce-sl
    u=min(W[x+1,M-1-x]-W[x,M-1-x] for x in range(M))-err;w=min(W[x,M-x]-W[x,M-1-x] for x in range(M))-err
    print('edge: D1h>=ce on level M-1:',u>=ce,' D2h>=ce-slope:',w>=wm,' slope>=ce-slope:',sl>=wm)
    T=[]
    for y in range(M):
        x=0
        while x+y<M and pol[x,y]: x+=1
        T.append(x)
    form=all(pol[x,y]==(x<T[y]) for (x,y) in W if x+y<M)
    print('threshold form:',form,' T(x2)=',T)
    for (x,y) in states:
        A=W[x+2,y]-W[x+1,y];B=W[x+1,y+1]-W[x,y+1]
        print('x=',(x,y),'D1h(x+e1)-ce=%.6e'%float(A-ce),' D1h(x+e2)-ce=%.6e'%float(B-ce),' (4.19) violated for certain:',A-B+2*err<0,' accept at x+e1, reject at x+e2 for certain:',A+err<ce and B-err>ce)
    ran=[(x,y) for x in range(M-1) for y in range(M-1-x)]
    print('min D11,D12,D22:',float(min(W[x+2,y]-2*W[x+1,y]+W[x,y] for x,y in ran)),float(min(W[x+1,y+1]-W[x+1,y]-W[x,y+1]+W[x,y] for x,y in ran)),float(min(W[x,y+2]-2*W[x,y+1]+W[x,y] for x,y in ran)))
if __name__=='__main__':
    run(Fr(24),lambda n:Fr(2*max(0,n-39)+max(0,n-50)),Fr(40402,10000),76,[(48,0),(47,0),(47,1)])
