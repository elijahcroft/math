# Tests of the hand proof. x=(1,1,1,1,y), pattern 1|3,1|4,2|3,2|5 only, w=y+2.
import time
from fractions import Fraction as F
from exist_mine import allr,pat,nec,idp
P0=((1,3),(1,4),(2,3),(2,5)); t0=time.time()
def family(y):                                  # predicted full list of candidates passing the necessary condition
    M=(y+1)*(y+2); out=set()
    for g in range(1,4*(y+3)**2):
        r1=(y+1)*g
        for j in range(1,y+2):
            if (y+2)*(1+r1)%j: continue
            r2=(y+2)*(1+r1)//j
            if r2<=r1+1 or r2%r1!=g-1: continue
            u=1+r1+r2; r=(r1,r2,M*u,(y+1)*(M+1)*u,(y+2)*(M+1)*u)
            if pat(r)==P0: out.add((r,j))
    return out
for y in range(1,7):
    x=(1,1,1,1,y); A=allr(x); S={r for N,r in A if pat(r)==P0 and nec(r,x)}; fam=family(y)
    print('y',y,'reflexive',len(A),'candidates',len(S),'match predicted list:',S=={r for r,j in fam},sorted((r[:2],j) for r,j in fam),'%.0fs'%(time.time()-t0),flush=True)
    for r,j in fam:                             # first atom: b=c2+j should be indecomposable of height j (1 if j=y+1)
        N=1+sum(m*a for m,a in zip(x,r)); b=N//r[1]+j; q=[1]+[a for a,m in zip(r,x) for _ in range(m)]
        h=F(sum(b*a%N for a in q),N); v=[b*a%N for a in set(q)]
        below=[e for e in range(1,b) if all(e*a%N<=s for a,s in zip(set(q),v))]
        assert h==(j if j<=y else 1) and not below,(r,j,h,below[:3])
print('first atom formula ok')
for w in range(3,41):                           # the one surviving candidate and its atoms (p, alpha=w-p, beta=0)
    y=w-2; r=(w*w-1,w**3,w**3*(w*w-1),w*w*(w-1)*(w**3+1),w**3*(w**3+1)); x=(1,1,1,1,y); N=1+sum(m*a for m,a in zip(x,r)); Pw=w*w-w+1
    assert N==(w-1)*w**3*(w**3+1) and pat(r)==P0 and all(N%a==0 for a in r) and nec(r,x)
    for p in range(1,w-1):
        a=next(z for z in range(0,w**3*(w*w-1),w*w-1) if z%w**3==w-p); b=Pw*a+p
        h=F(b%N+sum(m*(b*c%N) for m,c in zip(x,r)),N); assert h==p
        if w<=8 and p==min(2,w-2):
            v=[b]+[b*c%N for c in r]; below=[e for e in range(1,N) if e!=b and e<=b and all(e*c%N<=s for c,s in zip(r,v[1:]))]; assert not below; print('w',w,'y',y,'r',r,'N',N,'point',b,'height',h,'nothing below it','%.0fs'%(time.time()-t0),flush=True)
print('heights ok for w up to 40')
for y in (1,2,3): 
    w=y+2; r=(w*w-1,w**3,w**3*(w*w-1),w*w*(w-1)*(w**3+1),w**3*(w**3+1)); print('IDP decided from scratch y',y,idp(r,(1,1,1,1,y),1+sum(r[:4])+y*r[4]))
