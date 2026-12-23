# Exact confirmation (integers) of beta(p) and k(beta(p),p) from the float-interval scan, for all p<=PMAX and for selected larger p.
import csv,sys
from exact import restricted_sign
from math import comb
PMAX=int(sys.argv[1]); extra=[int(x) for x in sys.argv[2].split(',')] if len(sys.argv)>2 else []
rows={}
for f in ['out_2_600.csv','out_601_3000.csv']:
    for r in csv.DictReader(open(f)): rows[int(r['p'])]=r
def unres_col(p,M):
    # exact C(m+p,m)*V(m,p) for m=0..M at this p: iterate over p' columns keeping a column indexed by m
    col=[0]*(M+1)                     # p'=0: V(m,0)=0
    for pp in range(1,p+1):
        new=[0]*(M+1); new[0]=pp
        for m in range(1,M+1):
            n=m+pp
            v=new[m-1]+col[m]+comb(n-1,m)-comb(n-1,m-1)
            new[m]=v if v>0 else 0
        col=new
    return col
bad=0; cnt=0
for p in list(range(2,PMAX+1))+extra:
    r=rows[p]; m=int(r['m=beta(p)']); k=int(r['k'])
    col=unres_col(p,m+2)
    okb=(col[m]>0 and col[m+1]==0)
    if k<=m: okk=(restricted_sign(m,p,k)>0 and restricted_sign(m,p,k-1)==0)
    else: okk=(restricted_sign(m,p,m)==0)     # k=m+1 means no k<=m gives a gain
    cnt+=1
    if not(okb and okk): bad+=1; print('MISMATCH',p,m,k,okb,okk)
    if p in extra: print('p',p,'m',m,'k',k,'beta exact ok',okb,'k exact ok',okk)
print('compared',cnt,'values of p; mismatches',bad)
