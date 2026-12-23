# (1) exact check of Delta_n = 2 E[C(c,2)-s ; i reaches j] by enumerating all digraphs, n=2,3 (n+1 people); (2) shape of Delta_n for constant p
from fractions import Fraction as Fr
from itertools import product,combinations
from core import deltas
def reach(adj,U,i,j):
    if not (U>>i&1 and U>>j&1): return False
    seen=1<<i; st=[i]
    while st:
        v=st.pop(); new=adj[v]&U&~seen; seen|=new
        st+= [x for x in range(len(adj)) if new>>x&1]
    return bool(seen>>j&1)
law=[(Fr(1,3),Fr(1,5)),(Fr(2,3),Fr(7,10))]           # p=1/5 w.p. 1/3, 7/10 w.p. 2/3
for n in (2,3):
    N=n+1; full=(1<<N)-1; tot=Fr(0); i,j=0,1
    outs=[[sum(1<<x for x in c) for r in range(N) for c in combinations([u for u in range(N) if u!=v],r)] for v in range(N)]
    w=[sum(a*p**d*(1-p)**(n-d) for a,p in law) for d in range(N)]
    for ch in product(*outs):
        if not reach(ch,full,i,j): continue
        W=Fr(1)
        for m in ch: W*=w[bin(m).count('1')]
        cut=[v for v in range(N) if v in (i,j) or not reach(ch,full^(1<<v),i,j)]
        s=sum(1 for a,b in combinations([v for v in range(N) if v not in cut],2) if not reach(ch,full^(1<<a)^(1<<b),i,j))
        tot+=W*(len(cut)*(len(cut)-1)//2-s)
    phi=[sum(a*(1-p)**k for a,p in law) for k in range(n+2)]
    print(n,2*tot==deltas(phi,n+1)[0][n-1])
p=.05; De,F=deltas([(1-p)**k for k in range(122)],120)
print([(n,round(De[n-1],2)) for n in (5,15,20,25,30,40,60,80,100,118)])
