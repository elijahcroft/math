# independent check by listing all graphs: Delta_n directly, and the two-component formulas (constant infectious period)
from fractions import Fraction as F
from itertools import combinations
def comps(n,edges):
    p=list(range(n))
    def f(x):
        while p[x]!=x: x=p[x]
        return x
    for a,b in edges: p[f(a)]=f(b)
    d={}
    for v in range(n): d.setdefault(f(v),[0,0])[0]+=1
    for a,b in edges: d[f(a)][1]+=1
    return list(d.values())
def graphs(n):
    E=list(combinations(range(n),2))
    for m in range(1<<len(E)):
        ed=[E[i] for i in range(len(E)) if m>>i&1]; yield len(ed),len(E),comps(n,ed)
def a(n,p): return sum(p**e*(1-p)**(M-e)*sum(c*c for c,_ in C) for e,M,C in graphs(n)) if n>1 else F(n)
for n in range(1,5):
    for p in (F(1,7),F(1,3),F(3,5),F(9,10)):
        q=1-p; N=n+1; D=a(n+1,p)-2*a(n,p)+a(n-1,p); s1=s2=F(0)
        for e,M,C in graphs(N):
            w=p**e*q**(M-e)
            for i,(c,_) in enumerate(C):
                u=1/q**c-1
                for j,(d,ed) in enumerate(C):
                    if i!=j:
                        s1+=w*u*c*d*(c*d-u*ed/p); s2+=w*u*c*d*d*(c-u*F(2*N-2*c-d-1,2))
        assert n*(n+1)*D==2*s1==2*s2,(n,p,D,s1,s2)
print('two-component formulas agree with the direct second difference, n=1..4, 4 values of p')
