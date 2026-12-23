# Checks: (i) theta delta = delta + delta^2 + l_w Delta_2 ; (ii) l*S = sum T_k z^k/k! with T_k by enumeration of connected graphs (k<=5);
# (iii) conditional formula E[D | G-a] of Section 7 item 4, all graphs G-a on 4 vertices.
from fractions import Fraction as Fr
from itertools import combinations
from math import comb
from gf import run, series, mul
from brute import comps, R
y=Fr(2,3); M=8
w,C,S,T,FS,a,pos,neg=run(y,M)
l=[k*C[k] for k in range(M+1)]; lw=[l[k]*w**k for k in range(M+1)]
d=[l[k]*(w**k-1) for k in range(M+1)]; D2=[l[k]*(w**k-1)**2 for k in range(M+1)]
lhs=[k*d[k] for k in range(M+1)]; d2=mul(d,d,M); lD=mul(lw,D2,M)
print("(i) theta delta identity:", all(lhs[k]==d[k]+d2[k]+lD[k] for k in range(M+1)))
# closed form: (l+delta) S = 2 delta (1+delta)^2 (l+delta) - (theta delta - delta - delta^2)^2
Phi=[lhs[k]-d[k]-d2[k] for k in range(M+1)]
one=[Fr(1)]+[Fr(0)]*M; opd=[one[k]+d[k] for k in range(M+1)]
A=mul(lw,S,M); B=[2*x for x in mul(mul(d,mul(opd,opd,M),M),lw,M)]; Cc=mul(Phi,Phi,M)
print("    closed form of S:", all(A[k]==B[k]-Cc[k] for k in range(M+1)))
for k in range(2,6):
    edges=list(combinations(range(k),2)); tot=Fr(0)
    for mask in range(1<<len(edges)):
        adj=[[0]*k for _ in range(k)]; m=0
        for i,(u,v) in enumerate(edges):
            if mask>>i&1: adj[u][v]=adj[v][u]=1; m+=1
        if len(set(comps(k,adj,())))!=1: continue
        s=0
        for x in range(k):
            for z in range(k):
                if x!=z: s+=R(k,adj,())-R(k,adj,(x,))-R(k,adj,(z,))+R(k,adj,(x,z))
        tot+=y**m*s
    print("(ii) k",k,"T_k by enumeration == coefficient of l*S:",tot==T[k])
# (iii) N = 5: vertices 0=a,1=b,2,3,4.  G' = G-a on {1,2,3,4}.
p=Fr(2,5); q=1-p; ok=True
gam=lambda c: c*(1-q**c)
V=[1,2,3,4]; e2=list(combinations(V,2))
for mask in range(1<<len(e2)):
    adj=[[0]*5 for _ in range(5)]
    for i,(u,v) in enumerate(e2):
        if mask>>i&1: adj[u][v]=adj[v][u]=1
    # exact conditional expectation over a's edges
    ex=Fr(0)
    for am in range(16):
        ad=[row[:] for row in adj]; c=0
        for i,v in enumerate(V):
            if am>>i&1: ad[0][v]=ad[v][0]=1; c+=1
        ex+=p**c*q**(4-c)*(R(5,ad,())-R(5,ad,(0,))-R(5,ad,(1,))+R(5,ad,(0,1)))
    lab=comps(5,adj,(0,1)); sizes={}
    for v in (2,3,4): sizes[lab[v]]=sizes.get(lab[v],0)+1
    Bc=[c for cid,c in sizes.items() if any(adj[1][v] for v in (2,3,4) if lab[v]==cid)]
    oth=[c for cid,c in sizes.items() if not any(adj[1][v] for v in (2,3,4) if lab[v]==cid)]
    s=sum(gam(c) for c in oth)
    f=2*(1+s)*(gam(1+sum(Bc))-sum(gam(c) for c in Bc))-sum(gam(Bc[i])*gam(Bc[j]) for i in range(len(Bc)) for j in range(len(Bc)) if i!=j)
    ok&=(f==ex)
print("(iii) conditional formula given G-a:",ok)
