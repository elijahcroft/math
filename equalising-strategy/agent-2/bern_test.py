# independent check of the Bernstein tensor used by bern.py: evaluate it at random rational points and compare with Delta_n/(1-x_1) from core.py
import sys, random, numpy as np, sympy as sp
from fractions import Fraction as F
from math import comb
sys.argv=[sys.argv[0],sys.argv[1],'0']
n=int(sys.argv[1])
import importlib.util
src=open('bern.py').read().split("if os.path.exists(ck):")[0]
exec(src)
C,degs=build()
# undo scaling: C = L_total * true Bernstein coefficients, L_total = prod of lcms
Ltot=1
for d in degs:
    L=1
    for i in range(d+1): L=sp.ilcm(L,comb(d,i))
    Ltot*=int(L)
from core import a_seq
random.seed(5); ok=True
for _ in range(20):
    xs=[F(random.randint(0,12),12) for _ in range(n)]
    if xs[0]==1: continue
    val=F(0)
    it=np.nditer(np.zeros(C.shape),flags=['multi_index'])
    for _z in it:
        idx=it.multi_index; w=F(1)
        for ax,(i,d) in enumerate(zip(idx,degs)):
            w*=comb(d,i)*xs[ax]**i*(1-xs[ax])**(d-i)
        val+=w*C[idx]
    phi=[F(1)]
    for t in xs: phi.append(phi[-1]*t)
    phi.append(F(0))
    a,g=a_seq(phi,n+1)
    ok&=(val/Ltot==(a[n+1]-2*a[n]+a[n-1])/(1-xs[0]))
print("n=%d tensor agrees with direct computation at 20 random points:"%n,ok)
