import sys;sys.path.insert(0,'code')
from vnexact import V
from fractions import Fraction as Fr
lam,M,sl,ce,n=int(sys.argv[1]),int(sys.argv[2]),eval(sys.argv[3]),Fr(sys.argv[4]),int(sys.argv[5])
W=V(lam,M,sl,ce,n)
for a,b in ((0,0),(1,0),(0,1),(2,0),(3,0),(4,0)): 
    u=W[a+1,b]-W[a,b]-ce;print((a,b),'%.9e'%float(u),'reject' if u>0 else 'accept',(u.numerator%1000003,u.denominator%1000003))
