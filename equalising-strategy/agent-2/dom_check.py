# Check of the cut identity (Section 3 of result.md).
# (1) pointwise on random digraphs: sum over ordered (A,B) of N(V)-N(V-A)-N(V-B)+N(V-A-B) = sum over reaching pairs of (k+1)(k+2)-2*c2
# (2) in expectation, by enumerating ALL digraphs on 4 vertices: for the model with x in {x1 w.p. w, x2 w.p. 1-w}
#     E[sum] = (n+1) n Delta_n with n=3, Delta from the g-recursion (core.py)
import random, itertools
from fractions import Fraction as F
from core import a_seq
def reach(adj, verts, i, j):
    seen={i}; st=[i]
    while st:
        u=st.pop()
        if u==j: return True
        for w in verts:
            if w not in seen and adj[u][w]: seen.add(w); st.append(w)
    return False
def N(adj, verts):
    return sum(1 for i in verts for j in verts if i!=j and reach(adj,verts,i,j))
def lhs(adj,V):
    s=0
    for A in V:
        for B in V:
            if A==B: continue
            s+=N(adj,V)-N(adj,[v for v in V if v!=A])-N(adj,[v for v in V if v!=B])+N(adj,[v for v in V if v not in (A,B)])
    return s
def rhs(adj,V):
    s=0
    for i in V:
        for j in V:
            if i==j or not reach(adj,V,i,j): continue
            others=[v for v in V if v not in (i,j)]
            dom=[A for A in others if not reach(adj,[v for v in V if v!=A],i,j)]
            k=len(dom)
            c2=sum(1 for A,B in itertools.combinations([v for v in others if v not in dom],2)
                   if not reach(adj,[v for v in V if v not in (A,B)],i,j))
            s+=(k+1)*(k+2)-2*c2
    return s
random.seed(3); ok=True; negs=0
for t in range(300):
    m=random.randint(2,7); p=random.random(); V=list(range(m))
    adj=[[i!=j and random.random()<p for j in V] for i in V]
    l,r=lhs(adj,V),rhs(adj,V); ok&=(l==r); negs+=(r<0)
print("(1) pointwise identity on 300 random digraphs:",ok,"; graphs with negative value:",negs)
# (2)
V=[0,1,2,3]; x1,x2,w=F(1,3),F(4,5),F(1,4)
def pout(d):  # prob that a vertex has a given out-set of size d among 3 others
    return w*(1-x1)**d*x1**(3-d)+(1-w)*(1-x2)**d*x2**(3-d)
tot=F(0)
edges=[(i,j) for i in V for j in V if i!=j]
for bits in range(1<<12):
    adj=[[False]*4 for _ in V]
    for e,(i,j) in enumerate(edges):
        if bits>>e&1: adj[i][j]=True
    pr=F(1)
    for i in V: pr*=pout(sum(adj[i]))
    tot+=pr*rhs(adj,V)
phi=[w*x1**k+(1-w)*x2**k for k in range(6)]
a,g=a_seq(phi,4)
print("(2) E[sum] over all 4096 digraphs =",tot,"; (n+1) n Delta_n, n=3 =",12*(a[4]-2*a[3]+a[2]),"; equal:",tot==12*(a[4]-2*a[3]+a[2]))
