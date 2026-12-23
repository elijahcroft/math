import random
from fractions import Fraction as Fr
from math import comb,sqrt
from core import deltas,gk
# (1) cross-check of expT numerators for n=2,3 against core.py
for x in [Fr(1,3),Fr(2),Fr(7,5)]:
    phi=[1/(1+k*x) for k in range(6)]; phi=[Fr(v) for v in phi]; De,F=deltas(phi,5)
    D=lambda m:__import__('math').prod((1+j*x)**(m-j) for j in range(1,m))
    print('exp check',De[1]*D(3)==2*x+12*x**2+4*x**3, De[2]*D(4)==2*x+30*x**2+158*x**3+234*x**4+104*x**5+24*x**6)
for y in [Fr(1,3),Fr(2)]:
    phi=[1/(1+y)**k for k in range(6)]; De,F=deltas(phi,5)
    print('const check',De[1]*(1+y)**3==2*y+10*y**2+2*y**3, De[2]*(1+y)**6==2*y+22*y**2+80*y**3+44*y**4+10*y**5+2*y**6)
# (2) fixed two contacts: exact sign pattern
sg=[]
for n in range(2,71):
    phi=[Fr(comb(n-k,2),comb(n,2)) if n-k>=2 else Fr(0) for k in range(n+2)]
    g=[Fr(0)]*(n+2)
    for k in range(1,n+2): g[k]=1-sum(comb(k-1,j-1)*g[j]*phi[j]**(k-j) for j in range(1,k))
    f=lambda m:sum(k*(k-1)*comb(m,k)*g[k]*phi[k]**(m-k) for k in range(2,m+1))
    sg.append((n,f(n+1)-2*f(n)+f(n-1)))
print('two contacts negative for n =',[n for n,d in sg if d<0]); print('min',min((float(d),n) for n,d in sg))
# (3) log-convex phi that is not of the form E(1-p)^k : phi_k = max(q^k, c)
for n in [20,30,40,50]:
    best=(9,)
    for a in range(60,99,2):
        for c in range(1,30,1):
            q=a/100; phi=[max(q**k,c/100) for k in range(n+2)]
            De,F=deltas(phi,n+1); r=De[n-1]/(F[n+1]/(n*(n+1)))
            if r<best[0]: best=(r,a,c)
    print('log-convex max(q^k,c): n',n,best,flush=True)
