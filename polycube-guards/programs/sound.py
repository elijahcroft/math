# soundness test of the whole-cube rule against exact visibility, on random polycubes
import random,sys,time
from fractions import Fraction as Fr
from exact_vis import Poly
import itertools
random.seed(int(sys.argv[1]));t=time.time();D=[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
def rule(S,x,c):
    r=[]
    for i in range(3):
        d=c[i]-x[i];r.append(range(x[i]+1,c[i]+1) if d>=2 else range(c[i],x[i]) if d<=-2 else [c[i]])
    return all(q in S for q in itertools.product(*r))
n=bad=notrule=seen_nr=0
while time.time()-t<55:
    m=random.randint(4,12);S=[(0,0,0)]
    while len(S)<m:
        b=random.choice(S);d=random.choice(D);w=tuple(b[i]+d[i] for i in range(3))
        if w not in S:S.append(w)
    P=Poly(S)
    for _ in range(12):
        c=random.choice(S);x=random.choice(S)
        p=tuple(c[i]+Fr(random.randint(1,1008),1009) for i in range(3));a=P.sees(x,p)
        if rule(P.set,x,c):
            n+=1
            if a is None: bad+=1;print('BAD',S,x,c,p)
        else:
            notrule+=1;seen_nr+=a is not None
print('rule says covered:',n,'violations',bad,'| rule silent:',notrule,'of which point seen anyway',seen_nr)
