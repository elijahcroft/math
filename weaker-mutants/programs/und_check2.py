from und_check import W23
from exact1 import *
import numpy as np, sys
from fpp import ET
W=np.array([[0,0,1,1,1],[0,0,1,1,1],[1,1,0,0,0],[1,1,0,0,0],[1,1,0,0,0]])/4.
M=ET(W); d=np.array([3,3,-2,-2,-2.]); print('-sum dd ET =',-d@M@d)
for r in (Fr(1,100),Fr(1,1000),Fr(1,10**5)):
    for eps in (Fr(1,10**9),Fr(1,10**14)):
        s,x,T=test(W23(eps),r); print(float(r),float(eps),float(s/eps**2/((1-1/r)/(1-r**-5))))
