# Own check of the caterpillar theorem: all unrooted binary tree shapes, balanced colourings, n even (and the mean for n odd), exact counts.
from itertools import combinations
from functools import lru_cache
@lru_cache(None)
def shapes(n):                            # rooted binary shapes as nested tuples
    if n==1: return ((),)
    out=[]
    for a in range(1,n//2+1):
        for i,x in enumerate(shapes(a)):
            for j,y in enumerate(shapes(n-a)):
                if a==n-a and j<i: continue
                out.append((x,y))
    return tuple(out)
def clades(t):
    res=[]; c=[0]
    def go(s):
        if s==(): m=1<<c[0]; c[0]+=1
        else: m=go(s[0])|go(s[1])
        res.append(m); return m
    go(t); return res[:-1]
def cat(n):
    t=()
    for _ in range(n-1): t=((),t)
    return t
def law(t,n,p):                           # counts of phi = min over edges of min(H, n-H) over all p-subsets
    E=clades(t); L={}
    for B in combinations(range(n),p):
        b=sum(1<<i for i in B); f=min(min(h,n-h) for h in ((b^e).bit_count() for e in E)); L[f]=L.get(f,0)+1
    return L
for n in range(5,12):
    p=n//2; c=law(cat(n),n,p); tail=lambda L,t:sum(v for f,v in L.items() if f<=t); mean=lambda L:sum(f*v for f,v in L.items())
    dom=mn=tot=0
    for t in shapes(n):
        L=law(t,n,p); tot+=1; dom+=any(tail(L,x)>tail(c,x) for x in range(p+1)); mn+=mean(L)<mean(c)
    print('n',n,'shapes',tot,'threshold statement fails for',dom,'mean statement fails for',mn)
