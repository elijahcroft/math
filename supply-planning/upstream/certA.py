"""Exact certificate (integers/Fractions only in every check).
Model: m=2 stages, unlimited servers, rates mu1=mu2=1, Poisson arrivals lam, discount al, cost rate c(x1+x2), rejection cost ce.
1. a floating-point value iteration gives a guess; it is rounded to multiples of 2^-SH (exact rationals from here on).
2. residual F W(x) = c(|x|) - al W(x) + lam*min(ce, W(x+e1)-W(x)) [ce at |x|=M] + x1(W(x-e1+e2)-W(x)) + x2(W(x-e2)-W(x)) computed exactly.
   |F W| <= eps on |x|<=M  =>  |W - V_M| <= eps/al  (V_M = optimal value of the model that must reject at |x|=M).
3. edge conditions that make V_M = V (unlimited model) on |x|<=M.
4. sign of D1V at the states of interest.
"""
from fractions import Fraction as Fr
import sys, numpy as np
def guess(lam,al,c,ce,M,iters=60000):
    lam=float(lam);al=float(al);ce=float(ce);cc=np.array([float(z) for z in c]);W=M+3
    a=np.arange(W)[:,None]*np.ones((1,W));b=a.T;L=(a+b).astype(int);ins=L<=M;C=np.where(ins,cc[np.minimum(L,M)],0)
    V=np.zeros((W,W));Lam=lam+M+al
    acc=L<M
    for n in range(iters):
        up=np.roll(V,-1,0)-V
        r=C-al*V+lam*np.where(acc,np.minimum(ce,up),ce)
        s1=np.roll(np.roll(V,1,0),-1,1)-V; s2=np.roll(V,1,1)-V
        r=(r+a*s1+b*s2)*ins
        V=V+r/Lam
        if n%200==0 and np.abs(r).max()<2e-12: break
    return V
def main(lam,al,cf,ce,M,states,SH=60,slope=None):
    c=[cf(n) for n in range(M+1)]
    V=guess(lam,al,c,ce,M); D=1<<SH
    W={}
    for a in range(M+1):
        for b in range(M+1-a):
            n,d=float(V[a,b]).as_integer_ratio(); W[a,b]=Fr((n*D)//d,D)
    eps=Fr(0)
    for (a,b),w in W.items():
        r=c[a+b]-al*w
        r+= lam*min(ce,W[a+1,b]-w) if a+b<M else lam*ce
        if a: r+=a*(W[a-1,b+1]-w)
        if b: r+=b*(W[a,b-1]-w)
        eps=max(eps,abs(r))
    err=eps/al
    print('states',len(W),'max residual',float(eps),' error bound on V:',float(err),' on D1V:',float(2*err))
    # edge: on level M-1: D1V>=ce, D2V>=wm where wm=al*ce+ce-slope(M-1)  and slope>=(al+1)*wm
    sl=cf(M)-cf(M-1); wm=(al+1)*ce-sl
    u=min(W[a+1,M-1-a]-W[a,M-1-a] for a in range(M))-2*err; w=min(W[a,M-a]-W[a,M-1-a] for a in range(M))-2*err
    print('edge: slope',sl,'need D2V>=',float(wm),'have',float(w),'; need D1V>=ce',float(ce),'have',float(u),'; slope>=(al+1)wm',sl>=(al+1)*wm)
    ok= u>=ce and w>=wm and sl>=(al+1)*wm
    print('EDGE OK',ok)
    for (x,y) in states:
        A=W[x+2,y]-W[x+1,y];B=W[x+1,y+1]-W[x,y+1]
        print('x=',(x,y),'D1V(x+e1)-ce=%.6e'%float(A-ce),' D1V(x+e2)-ce=%.6e'%float(B-ce),' diff=%.6e'%float(A-B),' (4.19) violated for certain:',A-B+4*err<0,' accept at x+e1 / reject at x+e2 for certain:',A+2*err<ce and B-2*err>ce)
    return W,err,ok
if __name__=='__main__':
    W,err,ok=main(Fr(24),Fr(1,5),lambda n:Fr(4*max(0,n-39)+max(0,n-47)),Fr(61602,10000),70,[(45,0),(44,0),(46,0),(44,1)])
    # thresholds with certificate
    M=70;ce=Fr(61602,10000);T=[]
    for b in range(M):
        a=0
        while a+b<M and W[a+1,b]-W[a,b]<ce:a+=1
        T.append(a)
    sure=all(abs(W[a+1,b]-W[a,b]-ce)>2*err for a in range(M) for b in range(M-a))
    mono=all((W[a+1,b]-W[a,b]<ce)==(a<T[b]) for a in range(M) for b in range(M-a))
    print('T=',T);print('all decisions strict:',sure,' threshold form:',mono)
    mn=lambda f:min(f(a,b) for a in range(M-1) for b in range(M-1-a))
    print('min D11,D12,D22:',float(mn(lambda a,b:W[a+2,b]-2*W[a+1,b]+W[a,b])),float(mn(lambda a,b:W[a+1,b+1]-W[a+1,b]-W[a,b+1]+W[a,b])),float(mn(lambda a,b:W[a,b+2]-2*W[a,b+1]+W[a,b])))
