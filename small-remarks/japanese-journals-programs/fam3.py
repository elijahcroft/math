from cyc2x import V,g
from cyc import strength
from math import gcd
import itertools
def shape(a,b,c,d):
    z=complex(c,d)/complex(a,b); 
    if z.imag<0: z=z.conjugate()
    while True:
        z=complex(z.real-round(z.real),z.imag)
        if abs(z)<1-1e-12: z=-1/z
        else: return z
best={}
for k in (1,2,3,4):
    B=2*k+1
    for a in range(0,B+1):
        for b in range(-B,B+1):
            for c in range(-B,B+1):
                for d in range(-B,B+1):
                    if a*d-b*c==2*k*k:
                        z=shape(a,b,c,d); val=g(z.real,z.imag)
                        if k not in best or val>best[k][0]+1e-9: best[k]=(val,z,(a,b,c,d))
    print(k,best[k],'compare g(1/2+i)',g(.5,1))
