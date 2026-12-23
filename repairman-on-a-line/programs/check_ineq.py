# Exact test of the key inequality (E):  sum_m mu_m [F(sigma_m)-F(sigma)] + [F(T1)-F(sigma)]/p_x <= -2 A (b-x)
# cost is computed by brute force over all activity patterns (no formula of the proof is used)
import random,sys,time
from fractions import Fraction as Fr
from itertools import product
def cost(order,y,p):
    tot=Fr(0)
    for act in product((0,1),repeat=len(order)):
        pr=Fr(1);t=0;pos=0;s=0
        for a,i in zip(act,order):
            pr*=p[i] if a else 1-p[i]
            if pr==0:break
            if a:t+=abs(y[i]-pos);pos=y[i];s+=t
        if pr:tot+=pr*s
    return tot
def jumps(b,x): return (0<=x<b) or (b<x<=0)
def first_skip(o,y):
    # x = first client in the order that somebody before it jumps over; b = first client that jumps over x
    for k in range(len(o)):
        for i in range(k):
            if jumps(y[o[i]],y[o[k]]): return i,k
    return None
def moves(o,y,p):
    i,k=first_skip(o,y);b,x=o[i],o[k];s=1 if y[b]>0 else -1
    P=o[:i];C=o[i:k];S=o[k+1:]
    L=[c for c in C if s*y[c]<=0 ];R=[c for c in C if s*y[c]>0]
    kap=[];r=Fr(0)
    for c in C:
        if c in R:r+=p[c]
        else:kap.append(r)
    M=[1/z for z in kap]+[Fr(0)]
    mv=[(1/p[x],P+[x]+C+S)]
    for m in range(1,len(L)+1):
        A=L[:m];mu=M[m-1]-M[m];assert mu>=0
        mv.append((mu,P+A+[c for c in C if c not in A]+[x]+S))
    none=Fr(1)
    for c in R:none*=1-p[c]
    return mv,1-none,abs(y[b]-y[x])
if __name__=='__main__':
    random.seed(int(sys.argv[1]));T=float(sys.argv[2]);t0=time.time();cnt=0;tight=None;nl={}
    PR=[Fr(1),Fr(1,2),Fr(1,1000),Fr(999,1000),Fr(1,10),Fr(9,10),Fr(1,3)]
    while time.time()-t0<T:
        n=random.randint(2,7);sc=random.choice([3,6,30]);y=[]
        for _ in range(n):
            y.append(random.choice([-1,1])*random.randint(0,sc)*random.choice([1,1,1,100]))
        p=[random.choice(PR) if random.random()<.6 else Fr(random.randint(1,99),100) for _ in range(n)]
        o=list(range(n));random.shuffle(o)
        if first_skip(o,y) is None:continue
        mv,A,gap=moves(o,y,p);c0=cost(o,y,p)
        lhs=sum(w*(cost(q,y,p)-c0) for w,q in mv if w)
        assert lhs<=-2*A*gap,(o,y,p,lhs,A,gap)
        rr=lhs/(-2*A*gap);tight=rr if tight is None else min(tight,rr)
        nl[len(mv)-1]=nl.get(len(mv)-1,0)+1;cnt+=1
    print('instances',cnt,'by number of left clients between b and x',nl,'smallest ratio lhs/bound',tight,float(tight))
