# Exact arithmetic for the a priori repairman on a line. Two independent cost functions.
from fractions import Fraction as Fr
from itertools import permutations, product
def cost_scen(order, y, p, root=Fr(0)):
    """definition: enumerate all activity scenarios"""
    n=len(order); tot=Fr(0)
    for act in product((0,1),repeat=n):
        pr=Fr(1)
        for k,v in enumerate(order): pr*= p[v] if act[k] else 1-p[v]
        if pr==0: continue
        pos=root; t=Fr(0); s=Fr(0)
        for k,v in enumerate(order):
            if act[k]: t+=abs(y[v]-pos); pos=y[v]; s+=t
        tot+=pr*s
    return tot
def cost_pair(order, y, p, root=Fr(0)):
    """formula: sum over consecutive active pairs"""
    n=len(order); c=Fr(0); S=Fr(0)
    for j in range(n-1,-1,-1):
        v=order[j]; W=p[v]*(1+S); z=Fr(1)
        for i in range(j-1,-1,-1):
            u=order[i]; c+=W*z*p[u]*abs(y[u]-y[v]); z*=1-p[u]
        c+=W*z*abs(y[v]-root); S+=p[v]
    return c
def first_skip(order,y):
    for i,b in enumerate(order):
        J=[a for a in order[i+1:] if y[a]*y[b]>0 and abs(y[a])<abs(y[b])]
        if J: return i,J
    return None,[]
def has_skip(order,y): return first_skip(order,y)[0] is not None
