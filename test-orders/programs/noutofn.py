# Rostami, Creemers, Wei, Leus (KBI_1806 / EJOR 274 (2019) 876-885): Theorems 1,2,3, brute force, exact
from fractions import Fraction as F
from itertools import permutations, combinations
import random,sys
def closure(n,E):
    E=set(E); ch=True
    while ch:
        ch=False
        for a,b in list(E):
            for c,d in list(E):
                if b==c and (a,d) not in E: E.add((a,d)); ch=True
    return E
def cost(seq,c,p):
    r=F(1); t=F(0)
    for x in seq: t+=r*c[x]; r*=p[x]
    return t
def P(X,p):
    r=F(1)
    for x in X: r*=p[x]
    return r
def feas(X,E):
    X=list(X)
    for s in permutations(X):
        pos={x:k for k,x in enumerate(s)}
        if all(pos[a]<pos[b] for a,b in E if a in pos and b in pos): yield s
def cfmin(X,E,c,p): return min((cost(s,c,p) for s in feas(X,E)),default=F(0))
def ratio(x,c,p): return c[x]/(1-p[x])
def heur(X,E,c,p): # their eligible lowest ratio list
    X=set(X); s=[]
    while X:
        el=[x for x in X if not any((y,x) in E for y in X)]
        x=min(el,key=lambda x:ratio(x,c,p)); s.append(x); X.remove(x)
    return cost(s,c,p)
def cfmax(X,c,p): # non-increasing ratio order = max over all orders
    return cost(sorted(X,key=lambda x:-ratio(x,c,p)),c,p)
def maxsub(low,up,c,p):
    up=[x for x in up if x not in low]; best=F(0)
    for r in range(len(up)+1):
        for T in combinations(up,r): best=max(best,cfmax(list(low)+list(T),c,p))
    return best
def tests(n,E,c,p,i,j):
    N=set(range(n)); B=lambda x:{a for a,b in E if b==x}; A=lambda x:{b for a,b in E if a==x}
    Bi,Bj,Ai,Aj=B(i),B(j),A(i),A(j)
    t1=all(ratio(k,c,p)<=ratio(q,c,p) for k in {i}|(Bi-Bj) for q in {j}|(Aj-Ai))
    L=c[j]*(1-p[i])*P(N-({j}|Aj|{i}|Ai),p)
    phiB=heur(Bi,E,c,p)
    rest=N-({j}|Bj|Aj|{i}|Bi|Ai)
    phiij=maxsub(set(),rest,c,p)
    t2=L>=(c[i]*P(Bj|Bi,p)+P(Bj,p)*phiB)*(1-p[j]*P(N-({j}|Bj|{i}|Bi|Ai),p))+P(Bj|Bi,p)*phiij*max(F(0),p[i]-p[j]*P(Aj,p))
    phibj=maxsub(Bi-Bj,N-({j}|Bj|Aj|{i}|Ai),c,p)
    t3=L>=(c[i]*P(Bj|Bi,p)+P(Bj,p)*phibj)*(1-p[j]*P(Aj,p))
    return t1,t2,t3
if __name__=='__main__':
    random.seed(int(sys.argv[1])); cnt=[0,0,0]; bad=[0,0,0]; ex=[None]*3
    for trial in range(int(sys.argv[2])):
        n=random.choice([3,4,4,5]); perm=list(range(n))
        E=closure(n,[(a,b) for a in range(n) for b in range(a+1,n) if random.random()<.3])
        c=[F(random.choice([0,1,1,2,3,5,10,20])) for _ in range(n)]; p=[F(random.choice([1,2,5,9,10,15,18,19]),20) for _ in range(n)]
        best=None; opt=[]
        for s in feas(range(n),E):
            v=cost(s,c,p)
            if best is None or v<best: best=v; opt=[s]
            elif v==best: opt.append(s)
        for i in range(n):
            for j in range(n):
                if i==j or (i,j) in E or (j,i) in E: continue
                t=tests(n,E,c,p,i,j); ok=None
                for q in range(3):
                    if t[q]:
                        cnt[q]+=1
                        if ok is None: ok=any(s.index(i)<s.index(j) for s in opt)
                        if not ok:
                            bad[q]+=1
                            if ex[q] is None or n<ex[q][0]: ex[q]=(n,sorted(E),[str(x) for x in c],[str(x) for x in p],(i,j),str(best),opt[:3])
    print('applied',cnt,'wrong',bad); print(ex)
