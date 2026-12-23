# which structural claims of Thm 4.1 fail?  V11>=0 [C(1)], V12>=0 [SM(1,2)], and policy: threshold in x1; T nonincreasing in x2
import numpy as np, sys, time, json
from arts9 import cost
from arts5 import T
def setup(t):
    t.i00=np.array([t.idx[(a,b,y)] for a,b,y in t.tr])
def second(t,V):
    return V[t.i20]-2*V[t.i10]+V[t.i00], V[t.i11]-V[t.i10]-V[t.i01]+V[t.i00], V[t.i02]-2*V[t.i01]+V[t.i00]
def run(t,p):
    mu2,lam,q,s,cf,al,le=p; M=t.M; EL=(1-np.prod([u/(u+al) for u in (1.,mu2)]))/al; ce=cf*EL
    V,acc,D=t.solve([1.,mu2],lam,q,cost(lam,q,s,le,M),ce,al)
    if not acc.any() or max(t.n[acc])>M-3: return None
    return V,acc,D,ce
def obj(t,p,what):
    r=run(t,p)
    if r is None: return None
    V,acc,D,ce=r; v11,v12,v22=second(t,V)
    if what=='v12': z=v12
    elif what=='v11': z=v11
    elif what=='v22': z=v22
    else:
        lam=np.array(p[1])[[y for _,_,y in t.tr]]
        d0=D[t.i00]-ce; d1=D[t.i01 if what=='mono' else t.i10]-ce     # reject at x, accept at x+e2 (mono) / x+e1 (thr)
        vv=v12 if what=='mono' else v11
        z=np.where(np.isfinite(d0)&np.isfinite(d1)&(vv<-1e-9*ce),np.maximum(-d0,d1),9*ce)
        if not (z<8*ce).any(): k=int(np.argmin(vv)); return 1+float(vv[k]/ce),t.tr[k],int(max(t.n[acc]))
    k=int(np.argmin(z)); return float(z[k]/ce),t.tr[k],int(max(t.n[acc]))
def climb(what,K,M,T0,seed,lez,seeds=()):
    rng=np.random.default_rng(seed); t=T(M,K); setup(t); t0=time.time(); glob=(9,);n=0
    def start():
        if len(seeds) and rng.random()<.5: return json.loads(json.dumps(seeds[int(rng.integers(len(seeds)))]))
        lam=[float(rng.choice([.001,.1,1,3,10]))]+([1e4]+[float(rng.choice([.01,.1,1])) for _ in range(K-2)] if K>1 else []); q=[[0 if i==j else float(rng.choice([.01,.1,.5,1,3,10])) for j in range(K)] for i in range(K)]
        return [float(rng.choice([.1,.3,.6,1,3])),lam,q,int(rng.integers(1,5)),float(rng.uniform(.2,.95)),float(rng.choice([.03,.1,.3])),0. if lez else float(rng.choice([.01,.1,.4]))]
    def mut(p):
        p=[p[0],list(p[1]),[list(r) for r in p[2]],p[3],p[4],p[5],p[6]]
        for _ in range(int(rng.integers(1,4))):
            k=int(rng.choice([0,1,2,2,3,4,4,5,6])); f=float(np.exp(rng.normal()*rng.choice([.01,.05,.3,1])))
            if k==0: p[0]=min(30,max(.02,p[0]*f))
            elif k==1: i=rng.integers(K); p[1][i]=min(1e5,max(1e-3,p[1][i]*f))
            elif k==2:
                if K>1:
                    i,j=rng.integers(K,size=2); p[2][i][j]=min(100.,max(1e-3,p[2][i][j]*f)) if i!=j else 0
            elif k==3: p[3]=max(1,p[3]+int(rng.choice([-1,1])))
            elif k==4: p[4]=min(.995,max(.005,p[4]*f))
            elif k==5: p[5]=min(2.,max(.01,p[5]*f))
            else: p[6]=0. if lez else min(20.,max(1e-3,p[6]*f))
        return p
    while time.time()-t0<T0:
        cur=start(); cv=obj(t,cur,what); n+=1
        if cv is None: continue
        fail=0
        while fail<200 and time.time()-t0<T0:
            p=mut(cur); r=obj(t,p,what); n+=1
            if r and r[0]<cv[0]-1e-12: cv=r; cur=p; fail=0
            else: fail+=1
        if cv[0]<glob[0]: glob=cv+(cur,)
    print(what,'K',K,'le0' if lez else 'le>0','evals',n,'best %.4g'%glob[0],glob[1:],flush=True)
if __name__=="__main__":
    for what in ('v22','v12','v11'):
        climb(what,1,11,9,1,True); climb(what,2,8,14,2,True)
    for what in ('mono','thr'): climb(what,2,8,18,3,True)
