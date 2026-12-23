# numerical tests of every lemma used in result.md (floats; the proof does not rely on them)
import numpy as np, random
from math import sqrt,pi,log
rng=np.random.default_rng(7); random.seed(7)
def gl(m,a,b):
    x,w=np.polynomial.legendre.leggauss(m); return a+(b-a)*(x+1)/2, w*(b-a)/2
def beta(t,q):   # 0 at q/4, 1 on [q/2,3q/2], 0 at 7q/4 ; Lipschitz (piecewise linear)
    return np.clip(np.minimum((t-q/4)/(q/4),(7*q/4-t)/(q/4)),0,1)
def dist(ws,t):  # law of S(t) for integer weights
    d=np.zeros(sum(ws)+1); d[0]=1; top=0
    for w in ws:
        top+=w; nd=d*(1-t); nd[w:]+=t*d[:len(d)-w]; d=nd
    return d
def bump(u):
    u=np.abs(u); r=np.zeros_like(u); r[u<=.5]=1
    m=(u>.5)&(u<1); s=(u[m]-.5)*2; a=np.exp(-1/(1-s)); b=np.exp(-1/s); r[m]=a/(a+b); return r
U,UW=gl(400,0,1); PH=bump(U)
def Kf(y,lam):
    y=np.asarray(y,float)
    if lam==0: return (y>0).astype(float)
    return .5+(np.sin(np.outer(y/lam,U))*(PH*UW/U)).sum(1)/pi
# T1 identities: V = int eta E[Psi h_i], sum rule, Neumann series
def T1():
    worst=[0,0,0]
    for _ in range(20):
        n=random.randint(3,9); ws=[random.randint(1,12) for _ in range(n)]; W=sum(ws); q=random.uniform(.15,.5)
        th=random.uniform(0,1/(20*max(ws))); f=lambda y: np.cos(th*y+.3)
        x=random.uniform(0,W); ts,tw=[],[]
        for a,b in ((q/4,q/2),(q/2,3*q/2),(3*q/2,7*q/4)):
            u,v=gl(20,a,b); ts+=list(u); tw+=list(v)
        ts=np.array(ts);tw=np.array(tw);et=beta(ts,q)
        grid=np.arange(W+1); Vs=np.zeros(n); Vh=np.zeros(n); Vn=np.zeros(n); rhs=0
        for t,w,e in zip(ts,tw,et):
            full=dist(ws,t); dbeta=(4/q if t<q/2 else (-4/q if t>3*q/2 else 0))
            rhs+=w*dbeta*(full@f(x-grid))
            for i in range(n):
                di=dist(ws[:i]+ws[i+1:],t); g=np.arange(len(di)); wi=ws[i]
                Vs[i]+=w*e*(di@(f(x-g)-f(x-wi-g)))
                Vh[i]+=w*e*((1-t)*(di@f(x-g))/(1-t)+t*(di@f(x-wi-g))*(-1/t))
                # Neumann
                s=0
                for j in range(12):
                    val=0
                    for m in range(j+2):
                        from math import comb
                        val=val+(-1)**m*comb(j+1,m)*(full@f(x-m*wi-grid))
                    s+=t**j*val
                Vn[i]+=w*e*s
        worst[0]=max(worst[0],abs(Vs-Vh).max()); worst[1]=max(worst[1],abs(Vs.sum()-rhs)); worst[2]=max(worst[2],abs(Vs-Vn).max())
    print("T1 identities (h_i form, sum rule, Neumann): max error",worst)
# T2 occupation time: N * || |{t<=b0 : S(t) in I}| ||_2 , Monte Carlo
def T2():
    res=0
    for _ in range(40):
        q=random.choice([.05,.1,.25,.5]); N=random.choice([20,60,200]); rho=1.0
        ws=np.concatenate([rho*rng.choice([1,1.5,2,7],N), rng.random(random.choice([0,50,400]))*rho])
        W=ws.sum(); b0=7*q/4; y=W*q*random.uniform(.5,1.2); acc=[]
        for _ in range(1500):
            u=rng.random(len(ws)); o=np.argsort(u); s=np.cumsum(ws[o]); ut=u[o]
            i=np.searchsorted(s,y,'left'); T=0 if y<=0 else ut[i]; j=np.searchsorted(s,y+rho,'left'); T2=ut[j] if j<len(ws) else 1
            acc.append(max(0,min(T2,b0)-min(T,b0)))
        res=max(res,N*sqrt(np.mean(np.square(acc))))
    print("T2 max N*||occupation time||_2 (bounded constant expected):",res)
if __name__=="__main__": T1(); T2()
