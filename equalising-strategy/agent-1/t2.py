import sys; from core import *
import random,math,time
random.seed(int(sys.argv[2]) if len(sys.argv)>2 else 0)
kind=sys.argv[1]
def build(kind,p,N):
    if kind=='decr':
        phi=[1.0]
        for x in p: phi.append(phi[-1]*math.exp(-math.exp(x)))
    elif kind=='logconvex':
        r=sorted([math.exp(x) for x in p],reverse=True); phi=[1.0]
        for x in r: phi.append(phi[-1]*math.exp(-x))
    elif kind=='cm':
        m=len(p)//2; w=[math.exp(x) for x in p[:m]]; s=sum(w); q=[math.exp(-math.exp(x)) for x in p[m:]]
        phi=[1.0]+[sum(a/s*b**k for a,b in zip(w,q)) for k in range(1,N+1)]
    return phi
def ratio(phi,n):
    F=pairs(phi,n+1); return (F[n+1]-2*F[n]+F[n-1])/(F[n+1]/(n*(n+1)))
for n in [5,8,12,16,20]:
    N=n+1; best=9; t=time.time()
    dim = N if kind!='cm' else 6
    while time.time()-t<11:
        p=[random.gauss(-1,2) for _ in range(dim)]; f=ratio(build(kind,p,N),n); st=1.0
        it=0
        while st>0.01 and time.time()-t<11:
            q=[x+(random.gauss(0,st) if random.random()<.5 else 0) for x in p]
            try: g=ratio(build(kind,q,N),n)
            except Exception: g=9
            it+=1
            if g<f: p,f=q,g; st*=1.2
            else: st*=0.95
        if f<best: best=f; bp=build(kind,p,N)
    print(kind,n,round(best,5),['%.3g'%x for x in bp],flush=True)
