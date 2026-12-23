# IDP test from the definition of box points: every box point of height>=2 must split off a height-1 box point
from math import gcd
def info(r,x):
    N=1+sum(a*b for a,b in zip(r,x))
    if any(N%a for a in r): return N,False,None
    c=[N//a for a in r]
    h=lambda b:b-sum(m*(b//k) for m,k in zip(x,c))
    ones=[b for b in range(1,N) if h(b)==1]
    idp=True
    for b in range(1,N):
        if h(b)>=2:
            if not any(o<b and all(o%k<=b%k for k in c) for o in ones): idp=False;break
    return N,True,idp
div=lambda r:[(i+1,j+1) for i in range(len(r)) for j in range(len(r)) if i!=j and r[j]%r[i]==0]
for r,x in (((2,6,9),(1,1,1)),((3,12,8),(1,1,1)),((6,175,1050,168,1400),(1,1,1,1,2)),((6,168,175,1050,1400),(1,1,1,1,2)),((15,64,960,3120,4160),(1,1,1,1,2)),((8,27,216,504,756),(1,1,1,1,1))):
    print(r,x,'N, reflexive, IDP =',info(r,x),'divisibilities',div(r))
