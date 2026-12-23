# own brute-force test: moving a branch past two inner vertices = sum of two one-swap differences; one-swap formula 2(g_{k-1}-g_{k-2})
import random, itertools
from math import comb
random.seed(5)
def sub(leaves):
    if len(leaves)==1: return leaves[0]
    i=random.randint(1,len(leaves)-1); return (sub(leaves[:i]),sub(leaves[i:]))
def score(t,f):
    def go(u):
        if isinstance(u,int): return (1<<(f>>u&1)),0
        a,x=go(u[0]); b,y=go(u[1]); return (a&b,x+y) if a&b else (a|b,x+y+1)
    return go(t)[1]
def G(m): return [comb(m-1-j,j)*2**j if m-1-j>=j else 0 for j in range(12)]
def mul(a,b): return [sum(a[i]*b[k-i] for i in range(k+1)) for k in range(12)]
def nni(sz,k):
    g=[1]+[0]*11
    for m in sz: g=mul(g,G(m))
    return 2*((g[k-1] if k>=1 else 0)-(g[k-2] if k>=2 else 0))
bad=tot=0
for _ in range(60):
    n=random.randint(5,11); cuts=sorted(random.sample(range(1,n),4)); L=list(range(n)); random.shuffle(L); parts=[L[a:b] for a,b in zip([0]+cuts,cuts+[n])]
    P,Q0,Q1,Q2,Q3=[sub(p) for p in parts]; p,q0,q1,q2,q3=map(len,parts)
    T=(((P,Q0),Q1),(Q2,Q3)); T2=((Q0,Q1),(Q2,(P,Q3)))                         # P next to Q0, then next to Q3
    X=[score(T,f) for f in range(2**n)]; Y=[score(T2,f) for f in range(2**n)]
    N1=((P,Q0),(Q2,Q3)) if False else None
    for k in range(1,max(X)+1):
        D=sum(y-x for x,y in zip(X,Y) if x==k); tot+=1; bad+= D!=nni((p,q0+q1,q2,q3),k)+nni((p,q0,q1,q2+q3),k)
print('SPR past two vertices: cases',tot,'mismatches',bad)
bad=tot=0
for k in range(2,40):
    for n in range(2*k+3,3*k+3):
        g=[comb(n-7-j,j)*2**j if n-7-j>=j else 0 for j in range(k)]; tot+=1; bad+= not g[k-1]<g[k-2]
print('sharpness (2,2,2,n-6): cases',tot,'failures',bad)
for n in range(12,17): print(n,'characters with score 3:',(2*n-9)*comb(n-4,2)*8//3)
