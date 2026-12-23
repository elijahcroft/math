from core import *
import sys
def maxgain(n,g):
    x=cand(n,g); L=solve(x,g); out=[]
    for k in range(n//2):
        v,y,_=best_reply(x[:k]+x[k+1:],g); out.append((v-L[k],k,y))
    return out
for n in (4,6,8,10,12):
    lo,hi=F(1),F(4000)
    assert max(maxgain(n,hi))[0]==0
    for _ in range(22):
        mid=(lo+hi)/2
        d=maxgain(n,mid)
        if max(d)[0]>0: lo=mid
        else: hi=mid
    d=maxgain(n,lo); x=cand(n,lo)
    print(n,'threshold ~',float(lo),float(hi),' at lo: ',[(float(a),k,float(y)) for a,k,y in d],' x=',[round(float(v),4) for v in x[:n//2]],flush=True)
