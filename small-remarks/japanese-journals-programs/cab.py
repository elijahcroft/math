import sys, numpy as np
from fractions import Fraction as F
from lp import *
def build(L,a=2,b=1,N=7,w1=(7,3),w2=(9,1),fine=False,mode='both'):
    # points 0..N*L ; cables a*L, b*L closed. symmetric reduction under y->NL-y
    S=N*L; step=1
    pts=list(range(0,S+1))
    D=[]
    for x in range(0,S-a*L+1):
        for u in range(0,S-b*L+1):
            D.append((x,u))
    cov=np.zeros((len(D),S+1),dtype=np.int8)
    for i,(x,u) in enumerate(D):
        cov[i,x:x+a*L+1]=1; cov[i,u:u+b*L+1]=1
    # dedupe & drop dominated symmetric copies
    cov=np.unique(cov,axis=0)
    keep=[]
    seen=set()
    for r in cov:
        t=r.tobytes(); s=r[::-1].tobytes()
        if s in seen: continue
        seen.add(t); keep.append(r)
    cov=np.array(keep)
    rows=[]; names=[]
    if mode!='2':
        for y in range(0,S//2+1):
            rows.append((cov[:,y].astype(int)+cov[:,S-y])*w1[0]*w2[1]*1); names.append((y,))
    if mode!='1':
        for y in range(S+1):
            for z in range(y,S+1):
                if (S-z,S-y)<(y,z): continue
                rows.append((cov[:,y].astype(int)*cov[:,z]+cov[:,S-y].astype(int)*cov[:,S-z])*w2[0]*w1[1]); names.append((y,z))
    A=np.array(rows).T   # rows = Defender, cols = Infiltrator ; true payoff/target = A/(2*w1[1]*w2[1])
    return cov,A,names,2*w1[1]*w2[1]
if __name__=='__main__':
    L=int(sys.argv[1]); mode=sys.argv[2] if len(sys.argv)>2 else 'both'
    cov,A,names,sc=build(L,mode=mode)
    print('L',L,A.shape,flush=True)
    B,T=simplex(A.astype(float),np.ones(A.shape[0]),np.ones(A.shape[1]))
    v=1/T[-1,-1]/sc
    print('float value',v)
    if len(sys.argv)>3:
        r=exact(A.tolist(),[1]*A.shape[0],[1]*A.shape[1],B)
        z,y,okp,okd,o1,o2=r
        print('exact',okp,okd,o1==o2,1/o1/sc)
        for j,v in enumerate(z):
            if v: print('inf',names[j],v/o1)
        for i,v in enumerate(y):
            if v: print('def',''.join(map(str,cov[i])),v/o2)
