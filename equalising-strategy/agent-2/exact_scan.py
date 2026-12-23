# exact (Fraction) check of Delta_n>0 for genuine moment sequences, n up to 40; and min of Delta_n/(2 r_{n+1})
from fractions import Fraction as F
from core import *
import itertools, time
t0=time.time(); N=40; cnt=0; worst=(9,None); nonmono=None
laws=[]
for q in [F(1,10),F(1,2),F(13,20),F(7,10),F(3,4),F(4,5),F(9,10),F(19,20),F(99,100)]:
    laws.append(([F(1)],[q]))
    for w in [F(1,1000),F(1,20),F(1,2)]:
        laws.append(([w,1-w],[F(0),q])); laws.append(([w,1-w],[F(1),q])); laws.append(([w,1-w],[F(1,3),q]))
        laws.append(([w/2,w/2,1-w],[F(0),F(1),q]))
for ws,xs in laws:
    phi=phi_from_law(ws,xs,N); a,g=a_seq(phi,N); d=deltas(a); cnt+=1
    assert all(gk>=0 for gk in g[1:])
    for n,dd in enumerate(d,1):
        assert dd>0 or all(x==1 for x in xs), (ws,xs,n)
        r=(a[n+1]-(n+1))/F(n*(n+1))
        if r>0 and dd/(2*r)<worst[0]: worst=(dd/(2*r),(n,ws,xs))
    if nonmono is None and any(d[i+1]<d[i] for i in range(len(d)-1)) and len(xs)==1:
        i=[i for i in range(len(d)-1) if d[i+1]<d[i]][0]; nonmono=(xs,i+1,float(d[i]),float(d[i+1]))
print("laws:",cnt,"n up to",N-1,"all Delta_n>0 exactly; min Delta_n/(2 r_{n+1}) = %.5f at"%float(worst[0]),worst[1][0],[str(t) for t in worst[1][1]],[str(t) for t in worst[1][2]])
print("Delta_n not monotone in n, e.g. constant x =",nonmono, "time %.0fs"%(time.time()-t0))
