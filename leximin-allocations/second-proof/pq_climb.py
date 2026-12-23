import random, sys, time, numpy as np
from lexlp import feasible_vectors, maximal, simplex
import gen
seed=int(sys.argv[1]); tmax=float(sys.argv[2]); random.seed(seed)
gen.MAXC=int(sys.argv[3]) if len(sys.argv)>3 else 16; gen.MAXM=5
def pq(types,caps):
    sz=1
    for t in types: sz*=t[2]+1
    if sz>5000: return None
    try:
        reach=feasible_vectors(types,caps); V=maximal(reach).astype(float)
        dem=np.array([t[0] for t in types],float); mult=np.array([t[2] for t in types],float)
        D=(np.argwhere(reach)@dem).max()
        K=len(V); Tn=len(types)
        A=np.zeros((Tn+1,K+Tn)); b=np.zeros(Tn+1)
        A[:Tn,:K]=V.T; A[:Tn,K:]=np.eye(Tn); b[:Tn]=mult/2
        A[Tn,:K]=1; b[Tn]=1
        c=np.zeros(K+Tn); c[:K]=-(V@dem)
        r=simplex(c,A,b)
    except Exception as e: return None
    if r is None: return None
    return -r[0]/D
best=9; t0=time.time()
while time.time()-t0<tmax:
    types,caps=gen.rand_inst(); types=gen.fix(types,caps)
    s=pq(types,caps)
    if s is None: continue
    stall=0
    while stall<80 and time.time()-t0<tmax:
        t2,c2=gen.mutate(types,caps); s2=pq(t2,c2)
        if s2 is not None and s2<=s:
            stall = 0 if s2<s-1e-9 else stall+1
            types,caps,s=t2,c2,s2
        else: stall+=1
    if s<best-1e-9:
        best=s; print(best,[(d,sorted(a),m) for d,a,m in types],caps,flush=True)
