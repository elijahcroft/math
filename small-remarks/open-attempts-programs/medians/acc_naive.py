# Separate check straight from the definitions: breakpoint distance, z in [x,y] iff d(x,z)+d(z,y)=d(x,y) (paper eq. 5 / Lemma 2), closure from X
from itertools import permutations
import random, numpy as np, time
random.seed(8)
def run(n,X,cls,adj,D):
    k=len(X); U=set().union(*[adj[x] for x in X]); tot=[sum(n-1-len(adj[c]&adj[x]) for x in X) for c in range(len(cls))]
    best=min(tot); med=[c for c in range(len(cls)) if tot[c]==best]; assert best==(k-1)*(n-1) and all(adj[c]<=U for c in med)
    m=np.array(med); acc=list(X); left=np.array([c for c in med if c not in X]); t=1
    while t<len(acc) and len(left):
        for u in range(t):
            a,b=acc[t],acc[u]; hit=D[a,left].astype(int)+D[left,b]==D[a,b]
            if hit.any(): acc+=left[hit].tolist(); left=left[~hit]
            if not len(left): break
        t+=1
    return len(med),len(left)
for n,lim in ((6,None),(7,60)):
    cls=[p for p in permutations(range(n)) if p[0]<p[-1]]; adj=[frozenset(frozenset(p[i:i+2]) for i in range(n-1)) for p in cls]
    ed={frozenset((i,j)):t for t,(i,j) in enumerate((i,j) for i in range(n) for j in range(i+1,n))}; V=np.zeros((len(cls),len(ed)),np.int16)
    for c,a in enumerate(adj):
        for e in a: V[c,ed[e]]=1
    D=(n-1-V@V.T).astype(np.int8); i0=cls.index(tuple(range(n))); far=[c for c in range(len(cls)) if D[i0,c]==n-1]
    tr=[(i0,a,b) for x,a in enumerate(far) for b in far[x+1:] if D[a,b]==n-1]; print('n',n,'triples with identity',len(tr)); 
    if lim: tr=random.sample(tr,lim)
    res=[run(n,list(T),cls,adj,D) for T in tr]; print('  tested',len(res),'medians min/max',min(r[0] for r in res),max(r[0] for r in res),'inaccessible medians in total',sum(r[1] for r in res))
