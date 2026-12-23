import numpy as np, math, sys, time
from hopf_core import *
def ev(lg,N=260):
    par,ec=params(lg); es=fold(par,ec)
    if es is None or es<1e-9: return None
    # grid: log near e=0, square-root clustering at the fold
    u=np.linspace(0,1,N); e=es*np.where(u<.5,10**(-6*(1-2*u))*.5,1-.5*(2-2*u)**2); e=e[:-3]
    c2,c1,c0,A,B,ok,st=coef(e,*par); two,w1,w2=roots(c2,c1,c0)
    if not two.all(): return ('gap',par,es)
    L=np.log(-np.log1p(-e)); s1=np.diff(np.log(w1)+L)/np.diff(L); s2=np.diff(np.log(w2)+L)/np.diff(L)
    neg=np.where(s2<-1e-7)[0]; first=neg[0] if len(neg) else len(s2)
    later=s2[first:].max() if first<len(s2) else -9
    return ('ok',par,es,s1.min(),later,s2)
if __name__=="__main__":
    rng=np.random.default_rng(int(sys.argv[1])); T=float(sys.argv[2]); t0=time.time(); pool=[]; gap=0;n=0
    while time.time()-t0<T/2:
        lg=rng.uniform([-3,-3,-3,-1.5,-2,-4],[3,3,3,3,4,4]); r=ev(lg)
        if r is None: continue
        n+=1
        if r[0]=='gap': gap+=1; continue
        pool.append((r[3],-r[4],lg))
    print('random',n,'gap',gap,'e1<0:',sum(p[0]<-1e-6 for p in pool),'e2 returns >0:',sum(p[1]<-1e-6 for p in pool),'min e1',min(p[0] for p in pool),'max later e2',-min(p[1] for p in pool))
    for w in (0,1):
        cur=min(pool,key=lambda q:q[w]); v=cur[w]; lg=cur[2].copy(); s=.5; t1=time.time()
        while time.time()-t1<T/4:
            c=np.clip(lg+rng.normal(0,s,6),-6,6); r=ev(c)
            if r is None or r[0]=='gap': continue
            x=(r[3],-r[4])[w]
            if x<v: v=x; lg=c; s=min(s*1.3,1)
            else: s=max(s*.97,.01)
        print('climb',('min e1','-(max later e2)')[w],v,'at',np.round(lg,3).tolist(),'fold 1-M*=',ev(lg)[2])
