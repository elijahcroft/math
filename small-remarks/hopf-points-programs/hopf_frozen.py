import numpy as np, time, sys, math
from hopf_final import hump
from hopf_full import intervals, ecrit
rng=np.random.default_rng(int(sys.argv[1])); T=float(sys.argv[2]); t0=time.time(); n=0; multi=0; worst=[]; tuned=0
while time.time()-t0<T:
    g1=10**rng.uniform(-3,2); g2=g1*(1+10**rng.uniform(-2,3)); g3=10**rng.uniform(-6,3); k=10**rng.uniform(-1.5,3); d=1+10**rng.uniform(-1,8); KoG=10**rng.uniform(-6,4)
    mk=lambda d:(g1,g2,g3,g2*k,g1/k*g3*d,1.0,KoG)
    if rng.random()<.5:    # tune d to where the fold jumps: maximise |d log e*| by bisection between two decades
        a,b=1.001,1e9; I=lambda q:(lambda r:r[0][0][1]/r[1] if r[0] else 0)(intervals(mk(q),200))
        for _ in range(25):
            m=math.sqrt(a*b); v=I(m)
            if v==0 or v>1e-3: a=m
            else: b=m
        d=a*(1+rng.normal(0,.003)); tuned+=1
        if d<=1: continue
    p=mk(d); r=None
    try: Iv,ec=intervals(p,600)
    except Exception: continue
    if not Iv: continue
    n+=1
    if len(Iv)>1 or Iv[0][0]>0: multi+=1; print('several intervals',p,Iv[:3]); continue
    r=hump(p)
    if isinstance(r,tuple) or not np.isfinite(r): continue
    worst.append((r,p,Iv[0][1]))
worst.sort(key=lambda x:-x[0]); print('tested',n,'tuned tries',tuned,'several intervals',multi); print('largest relative dips',[('%.2g'%w[0],'e*=%.2g'%w[2]) for w in worst[:8]]); print(worst[0][1])
