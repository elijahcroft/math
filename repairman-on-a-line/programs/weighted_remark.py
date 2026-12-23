# unit weights matter: groups of clients at one point that are active together (= weight w) can make a skip optimal
from fractions import Fraction as Fr
from itertools import permutations,product
def cost(o,y,p,w):
    T=Fr(0)
    for act in product((0,1),repeat=len(o)):
        pr=Fr(1);t=pos=0;s=0
        for a,i in zip(act,o):
            pr*=p[i] if a else 1-p[i]
            if a:t+=abs(y[i]-pos);pos=y[i];s+=w[i]*t
        T+=pr*s
    return T
y=[10,-10,9];p=[Fr(1,5),Fr(1),Fr(1)];w=[100,20,1]
for c,o in sorted((cost(o,y,p,w),[y[i] for i in o]) for o in permutations(range(3))):print(c,float(c),o)
