# random + hill-climbing exact search, larger games. target: ratio S_A/S_B vs 2 and vs (2m+1)/(m+1)
import random, sys, time
from fractions import Fraction as F
from ex1 import joint, psmall
seed=int(sys.argv[1]); random.seed(seed); tlim=float(sys.argv[2])
def rpart(a):
    # random split of a into positive integers, few pieces favoured
    k=random.choice([1,1,2,2,2,3,3,4,5,a])
    k=min(k,a)
    cuts=sorted(random.sample(range(1,a),k-1)) if k>1 else []
    pts=[0]+cuts+[a]
    return [pts[i+1]-pts[i] for i in range(k)]
def score(Bs,m,T):
    A=tuple(sum(b) for b in Bs); B=tuple(x for b in Bs for x in b)
    s=sum(A)
    if not (1<=T<=s+m): return None
    SA=joint(A,m,T); SB=joint(B,m,T)
    if SB==0: 
        print("ZERO SB",A,B,m,T,flush=True); return None
    r=SA/SB
    return r, r*F(m+1,2*m+1)
def mutate(Bs,m,T):
    Bs=[list(b) for b in Bs]; x=random.random()
    if x<0.25: T+=random.choice([-2,-1,1,2])
    elif x<0.4: m=max(1,m+random.choice([-1,1]))
    elif x<0.7:
        b=random.choice(Bs); i=random.randrange(len(b)); b[i]=max(1,b[i]+random.choice([-1,1]))
    elif x<0.8:
        b=random.choice(Bs)
        if len(b)>1:
            i,j=random.sample(range(len(b)),2)
            if b[i]>1: b[i]-=1; b[j]+=1
    elif x<0.88:
        b=random.choice(Bs); i=random.randrange(len(b))
        if b[i]>1: c=random.randint(1,b[i]-1); b[i]-=c; b.append(c)
    elif x<0.94:
        b=random.choice(Bs)
        if len(b)>1: c=b.pop(); b[0]+=c
    elif x<0.97 and len(Bs)<6: Bs.append(rpart(random.randint(1,12)))
    elif len(Bs)>1: Bs.pop(random.randrange(len(Bs)))
    return Bs,m,T
t0=time.time(); best2=(0,); bestS=(0,); n=0; nearS=[]
while time.time()-t0<tlim:
    r=random.randint(1,6); m=random.randint(1,40)
    Bs=[rpart(random.randint(1,max(1,60//r))) for _ in range(r)]
    s=sum(map(sum,Bs)); T=random.randint(1,s+m)
    cur=score(Bs,m,T)
    if cur is None: continue
    obj=random.choice([0,1])
    for it in range(120):
        c2=mutate(Bs,m,T)
        if sum(map(sum,c2[0]))>70 or c2[1]>45 or sum(map(len,c2[0]))>40: continue
        sc=score(*c2); n+=1
        if sc is None: continue
        if sc[obj]>=cur[obj]: Bs,m,T=c2; cur=sc
    psmall.cache_clear()
    if cur[0]>best2[0]: best2=(cur[0],Bs,m,T); print("ratio",float(cur[0]),cur[0],Bs,m,T,flush=True)
    if cur[1]>bestS[0]: bestS=(cur[1],Bs,m,T); print("ratio/sharp",float(cur[1]),cur[1],Bs,m,T,flush=True)
    if cur[1]>=1 and not (len(Bs)==1 and all(x==1 for x in Bs[0])): print("SHARP-EQUAL-OR-VIOLATION",cur,Bs,m,T,flush=True)
print("evaluated",n,"best ratio",best2,"best vs sharp",bestS)
