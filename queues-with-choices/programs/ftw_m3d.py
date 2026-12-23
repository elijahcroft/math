import sys; sys.path.insert(0,'code')
from ftw4 import w; from fractions import Fraction as F
best=(-1,)
for lam in (F(1,20),F(1,10),F(1,5),F(2,5),F(1),F(2)):
    for Q in (F(95,100),F(97,100),F(98,100),F(99,100),F(995,1000)):
        r=[]
        for pp in (F(1,1000),F(1,50),F(1,20)):
            x=w(3,pp,lam,F(1),Q); r.append((x[4,4]-x[3,3],x[4,4]))
        d=r[1][0]-r[0][0]; e=r[2][0]-r[0][0]
        if max(d,e)>0: print("m=3 lam",lam,"q",Q,float(d),float(e))
        if d>best[0]: best=(d,lam,Q,r)
d,lam,Q,r=best; print("best",float(d),lam,Q,[ (str(a),str(b)) for a,b in r[:2]],[float(b) for a,b in r[:2]])
for m in (3,4,5,6,7):
    a=w(m,F(0),F(1,10),F(1),F(999,1000)); b=w(m,F(1,1000),F(1,10),F(1),F(999,1000)); print(m,"q=.999 lam=.1 slope sign at p=0:",(b[m+1,m+1]-b[m,m])>(a[m+1,m+1]-a[m,m]))
