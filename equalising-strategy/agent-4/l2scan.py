from fractions import Fraction as Fr
from gf import run
import sys,time
M=int(sys.argv[1])
for ys in sys.argv[2:]:
    y=Fr(ys); t=time.time()
    w,C,S,T,FS,a,pos,neg = run(y,M)
    r=[float(S[k]/pos[k]) for k in range(1,M+1)]
    mn=min(r); km=r.index(mn)+1
    print("y",y,"M",M,"min S/pos",round(mn,4),"at m",km,"last",round(r[-1],4),"S>=0",all(s>=0 for s in S),"T>=0",all(x>=0 for x in T),round(time.time()-t,1),flush=True)
