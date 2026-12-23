# Theorem 4: integer weights <= L, quota in [0.2,0.8]: is E/D = E*W/L bounded as the number of voters grows?
import numpy as np, time
from allq import dev_allq
fams={ # name: function of scale s -> classes
 "{2}x n,{1}x1":   lambda s:[(s,2),(1,1)],
 "{2}x n,{1}x3":   lambda s:[(s,2),(3,1)],
 "{2},{1} equal":  lambda s:[(s,2),(s,1)],
 "{3}x n,{2}x n":  lambda s:[(s,3),(s,2)],
 "{6}x n,{1}x5":   lambda s:[(s,6),(5,1)],
 "{6}x n,{4}x2,{3}x1": lambda s:[(s,6),(2,4),(1,3)],
 "{6,10,15} equal":lambda s:[(s,15),(s,10),(s,6)],
 "{6,10,15}+{1}x2":lambda s:[(s,15),(s,10),(s,6),(2,1)],
 "{4}x n,{6}x n,{1}x1": lambda s:[(s,6),(s,4),(1,1)],
 "{8}x n,{1}x7 (sqrt family, L fixed)": lambda s:[(s,8),(7,1)],
 "{8}x n,{1}x sqrt n": lambda s:[(s,8),(max(1,int(s**.5)),1)],
 "{16}x n,{1}x15": lambda s:[(s,16),(15,1)],
 "{4},{2} all even": lambda s:[(s,4),(s,2)],
}
for name,f in fams.items():
    row=[]
    for s in (25,50,100,200,400):
        cl=f(s); W=sum(c*a for c,a in cl); L=max(a for _,a in cl)
        d=dev_allq(cl); E=np.abs(d).sum(0); lo,hi=int(.2*W)+1,int(.8*W)
        row.append(round(float(E[lo:hi+1].max())*W/L,3))
    print(f"{name:38s} max E/D over q in [.2,.8], n-scale 25,50,100,200,400: {row}",flush=True)
