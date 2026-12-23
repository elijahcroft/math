from crit import crit
from decimal import Decimal as D
from math import log,exp
# D_k -> y=rho-1-ln rho ; rhs -> 1-exp(-y); rho>=1: D_k<rhs?
for rho in (0.3,0.6,0.9):
    y=rho-1-log(rho)
    for k in (100,1000,5000): a,b=crit(k,D(str(rho))); print(rho,k,float(a),float(b),"limits",y,1-exp(-y))
bad=[(k,r) for r in ('1','1.05','1.2','1.5','2','5','20') for k in list(range(2,60))+[100,300,1000,3000] if crit(k,D(r))[0]>=crit(k,D(r))[1]]
print("rho>=1 violations:",bad)
