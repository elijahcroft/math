# exact checks of every lemma of the proof, and of the two theorems, on many cases (Fractions)
import random,sys
from eq1 import *
from paperform import sig,tau
from scan import uniform,pairs
random.seed(7)
def right_system(pos,q,M,a):
    """facilities pos on the right of border q: returns (cost at q, first load) by treating q as a wall"""
    s=[p-q for p in pos]; b,_=equilibrium_general(s,a,M-q); l=(b[0] if b else M-q)
    return (1-a)*abs(pos[0]-q)+a*l,l
def equilibrium_general(s,a,M):
    if len(s)==1: return [],[]
    b,st=equilibrium(s,a,M); assert check(s,a,M,b)==0; return b,st
def om(m,a): return F(1) if m==0 else 1-a*a/(1+tau(m,a))
A=[F(1,1000),F(1,7),F(1,2),F(4,5),F(19,20),F(999,1000)]
cnt=0
for a in A:
    prev=None
    for m in range(1,9):
        assert 0<sig(m,a) and (m==1 or sig(m,a)<sig(m-1,a)); assert tau(m,a)>1-a and (m==1 or tau(m,a)<tau(m-1,a))
        for t in [F(j,8) for j in range(-8,9)]:
            if abs(t)<=F(1,2):                                   # Lemma 3 uniform
                D,_=right_system([F(2*j+1,2) for j in range(m)],t,F(m),a); assert D==(1+a)/2-sig(m,a)*t; cnt+=1
            D,_=right_system([F(2*(j//2)+1) for j in range(2*m)],t,F(2*m),a); assert D==1-tau(m,a)*t; cnt+=1   # Lemma 3 pairs
            if -1<=t<=0:                                          # Lemma 4: single at 1, then m-1 pairs
                pos=[F(1)]+[F(2*(j//2)+1) for j in range(2,2*m)]
                D,l1=right_system(pos,1+t,F(2*m),a); assert D==a+om(m-1,a)*(-t); cnt+=1
                for r in range(1,m):                             # Step 3 comparison: hole further away
                    pos=[F(2*(j//2)+1) for j in range(2*m)]; del pos[2*r]
                    D2,l2=right_system(pos,1+t,F(2*m),a); assert l2<=l1 and D2<=D; cnt+=1
print('lemma checks ok',cnt)
# theorem statements, every mover and every gap, exact
for n,al in [(n,A) for n in range(2,11)]+[(13,[F(1,2),F(99,100)]),(16,[F(1,50),F(49,50)])]:
    for a in al:
        s,M=uniform(n); U=1+(1-a)/(2*(a+sig(n-1,a)))
        for i in range((n+1)//2):
            o=s[:i]+s[i+1:]; mx=max(r[0] for r in (gap_max(o,k,a,M) for k in range(n)) if r)
            assert (mx==U) if i==0 else mx<U
        if n%2==0 and n>=4:
            s,M=pairs(n); t=tau(n//2-1,a); U=1+(1-a)*(1-t)/(a+2*t)
            for i in range(0,2*((n//2+1)//2),2):   # pairs r=1..ceil(K/2), the others are mirror images
                o=s[:i]+s[i+1:]; mx=max(r[0] for r in (gap_max(o,k,a,M) for k in range(n)) if r)
                assert (mx==U) if i==0 else mx<U,(n,a,i,mx,U)
    print('theorems exact ok n=',n,flush=True)
