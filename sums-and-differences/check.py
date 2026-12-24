# own checks for "dif(G) <= sum(G) is false"
import json,itertools,sys
from fractions import Fraction as F
E=None; g=json.load(open(sys.argv[1] if len(sys.argv)>1 else 'programs/graph86.json')); print(type(g).__name__, list(g)[:6] if isinstance(g,dict) else len(g))
# rebuild the 86-vertex graph from the definition instead of using the file
k=4
def nb(v): return [tuple((2 if t==i else 0)-v[t] for t in range(k)) for i in range(k)]
T=[(-1,1,1,0),(1,-1,1,0),(1,1,-1,0)]; dist={v:0 for v in T}; fr=T
for d in range(1,5):
    nx=[]
    for v in fr:
        for w in nb(v):
            if w not in dist: dist[w]=d; nx.append(w)
    fr=nx
V=list(dist); S=set(V); edges={frozenset((v,w)) for v in V for w in nb(v) if w in S}
lab={v:v[0]+20*v[1]+400*v[2]+8000*v[3] for v in V}
sums={sum(lab[v] for v in e) for e in edges}
print("vertices",len(V),"edges",len(edges),"labels distinct",len(set(lab.values()))==len(V),"sums",sorted(sums),"max degree",max(sum(v in e for e in edges) for v in V))
# Lemma 1 by brute force: all injective labellings of H with differences in D; rank of the cycle vectors must be >= 2
H=dict(v1=0,v2=1,v3=2,w1=3,w2=4,w3=5,z=6)
def rank2(a,b): return any(a[i]*b[j]!=a[j]*b[i] for i in range(len(a)) for j in range(len(a)))
def test(D):
    K=len(D); lab=[(s*d,tuple(s if t==j else 0 for t in range(K))) for j,d in enumerate(D) for s in(1,-1)]
    add=lambda *v: tuple(map(sum,zip(*v))); neg=lambda v: tuple(-x for x in v); n=bad=0
    by={}
    for x,v in lab: by.setdefault(x,[]).append(v)
    for (a1,A) in lab:
        for (b1,B) in lab:
            c=-(a1+b1)
            if c not in by: continue
            C=by[c][0]; f1,f2,f3=0,a1,a1+b1
            if len({f1,f2,f3})<3: continue
            rho=add(A,B,C)
            for (x1,P1) in lab:            # v1 -> w1
                for (y1,Q1) in lab:        # w1 -> z
                    z=x1+y1
                    if z in (0,f2,f3) or x1 in (0,f2,f3) or z==x1: continue
                    for (x2,P2) in lab:
                        w2=f2+x2; r=z-w2
                        if r not in by or w2 in (0,f2,f3,x1,z): continue
                        for (x3,P3) in lab:
                            w3=f3+x3; s=z-w3
                            if s not in by or w3 in (0,f2,f3,x1,z,w2): continue
                            n+=1; c12=add(A,P2,by[r][0],neg(Q1),neg(P1)); c23=add(B,P3,by[s][0],neg(by[r][0]),neg(P2))
                            if not(rank2(rho,c12) or rank2(rho,c23) or rank2(c12,c23)): bad+=1; print("rank 1!",D,a1,b1,x1,y1,x2,x3)
    return n,bad
tot=bad=0
for K,M in ((2,14),(3,12),(4,10),(5,8)):
    for D in itertools.combinations(range(1,M+1),K): n,b=test(D); tot+=n; bad+=b
print("labellings of the 7-vertex graph",tot,"with only one independent relation:",bad)
