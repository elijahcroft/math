# For every tree shape with n leaves: A_k(T), then exhaustive SPR neighbourhood. Report min (l(A,T') - l(A,T)).
import sys,time
from pars import *
n=int(sys.argv[1]); k=int(sys.argv[2])
shapes=all_shapes(n)
print("n",n,"k",k,"shapes",len(shapes),flush=True)
worst=None
t0=time.time()
for si,T in enumerate(shapes):
    cols,mask,m=alignment(T,n,k)
    base=score(T,cols,mask); assert base==k*m
    sT=splits(T,n); seen=set(); mn=None; nn=None
    for U in spr_neighbours(T):
        s=splits(U,n)
        if s==sT or s in seen: continue
        seen.add(s)
        d=score(U,cols,mask)-base
        if mn is None or d<mn: mn=d
    for U in nni_neighbours(T):
        s=splits(U,n)
        d=score(U,cols,mask)-base
        if nn is None or d<nn: nn=d
    if worst is None or mn<worst[0]: worst=(mn,si,shape_canon(T),m)
    if mn<=0: print("BAD",si,shape_canon(T),mn,m,flush=True)
    if si%20==0: print(si,"m",m,"minSPR",mn,"minNNI",nn,"#spr",len(seen),round(time.time()-t0),flush=True)
print("worst (2x for full alignment):",worst)
