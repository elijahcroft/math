# exact fractions, straight from the definition: (1) Theorem N family for random r>0, w; (2) excessivity on jump points for w<=1/2, r>1, both sides of V(1/r)=w/q
from fractions import Fraction as F
import random,time
from exact import bold,excess
rng=random.Random(7)
def thr(r,a,w,N=150):
    A=1+a;p=A/(1+r);q=1-w;k=0;g=1/r
    while g>=1: g*=p;k+=1
    lo,hi=bold(g,r,A,w,N); return lo/w**k,hi/w**k,w/q       # W(1/r) enclosure, w/q
