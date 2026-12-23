# claims for n=2r^2+2r+1: A=Q1+Q(2r+1) has strength exactly >= r ; B=Q1+Q(4r+1) (r even) / Q(4r+3) (r odd) has strength < r ; V(B)<V(A)
from cyc import strength; from cyc2x import V; import time
t=time.time(); fail=[]; mn=None; last=0
for r in range(2,1300):
    n=2*r*r+2*r+1; A=2*r+1; B=4*r+1 if r%2==0 else 4*r+3
    s=(r if r%2==0 else r+1)//2; e=1 if r%2==0 else -1
    assert n==8*s*s+4*e*s+1 and B==8*s+e
    for x,y in ((r+1,r),(-r,r+1)): assert (x+y*A)%n==0
    u=(3*s+e, s) if e==1 else (3*s-1,s)
    # lattice vectors of B, with sign e
    v1=(3*s+1,s) if e==1 else (3*s-1,s)
    v2=(-2*s+1,2*s+1) if e==1 else (2*s+1,-2*s+1)
    if e==1: assert (v1[0]+v1[1]*B)%n==0 and (v2[0]+v2[1]*B)%n==0 and v1[0]*v2[1]-v1[1]*v2[0]==n
    else:
        w1=(-3*s+1,s); w2=(2*s+1,2*s-1); assert (w1[0]+w1[1]*B)%n==0 and (w2[0]+w2[1]*B)%n==0 and abs(w1[0]*w2[1]-w1[1]*w2[0])==n
    if r<=60: assert strength(n,1,A)>=r and strength(n,1,B)<r
    if r<=400 or r%50==0:
        d=V(n,1,A)-V(n,1,B); last=(r,d)
        if d<=0: fail.append(r)
        elif r>8 and (mn is None or d<mn[1]): mn=(r,d)
print('r with V(B)>=V(A):',fail,' smallest gap for r>8:',mn,' last',last,round(time.time()-t,1),'s')
