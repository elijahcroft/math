# find a small instance where the DP that keeps only the cheapest order per (i,j,last side) is not optimal. exact fractions
import random,time
from fractions import Fraction as Fr
from itertools import combinations
def cost(seq):
    W=sum(p for _,p in seq);m=Fr(0);K=Fr(0)
    # E|X-y| = |E X - y| for skip-free orders
    for y,p in seq:
        W-=p;K+=p*abs(y-m)*(1+W);m=(1-p)*m+p*y
    return K,m
def merges(L,R):
    n=len(L)+len(R)
    for c in combinations(range(n),len(L)):
        s=[];i=j=0
        for k in range(n):
            if k in c:s.append(L[i]);i+=1
            else:s.append(R[j]);j+=1
        yield s
def naive(L,R):
    tot=sum(p for _,p in L+R);best={(0,0,0):(Fr(0),Fr(0),())}
    for d in range(len(L)+len(R)):
        for i in range(d+1):
            j=d-i
            for s in (0,1,2):
                if (i,j,s) not in best:continue
                K,m,o=best[i,j,s];W=tot-sum(p for _,p in o)
                for side,T,k,key in ((1,L,i,(i+1,j,1)),(2,R,j,(i,j+1,2))):
                    if k<len(T):
                        y,p=T[k];c=(K+p*abs(y-m)*(1+W-p),(1-p)*m+p*y,o+(T[k],))
                        if key not in best or c[0]<best[key][0]:best[key]=c
    return min(best[len(L),len(R),s] for s in (1,2) if (len(L),len(R),s) in best)
random.seed(3);t0=time.time();found=None;cnt=0
while time.time()-t0<40:
    n=random.choice([4,4,5]);a=random.randint(1,n-1);cnt+=1
    P=[Fr(k,10) for k in (1,5,9)]+[Fr(1,2)]
    L=[(-y,random.choice(P)) for y in sorted(random.sample(range(1,10),a))];R=[(y,random.choice(P)) for y in sorted(random.sample(range(1,10),n-a))]
    o=min(merges(L,R),key=lambda s:cost(s)[0]);c=cost(o)[0];v=naive(L,R)
    if v[0]>c:
        size=(n,sum(abs(y) for y,_ in L+R))
        if found is None or size<found[0]:found=(size,L,R,o,c,v);print(size,[(int(y),str(p)) for y,p in o],c,float(c),'naive',[(int(y),str(p)) for y,p in v[2]],v[0],float(v[0]))
print('tested',cnt)
