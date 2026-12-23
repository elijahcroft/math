# Independent check of the conditional second differences Dbar(d): enumerate every choice of target sets.
import re,time
from fractions import Fraction as Fr
from itertools import combinations,product,combinations_with_replacement as cwr
src=open('misc2.py').read(); exec("from math import comb\n"+src[src.index("def Dbar"):src.index("print('n=10 (2^9")])
def pairs(adj,U):
    t=0
    for i in range(len(adj)):
        if not U>>i&1: continue
        seen=1<<i; st=[i]
        while st:
            v=st.pop(); new=adj[v]&U&~seen; seen|=new
            for j in range(len(adj)):
                if new>>j&1: st.append(j)
        t+=bin(seen).count('1')
    return t
t0=time.time(); tot=0
for n in (1,2,3,4):
    N=n+1; full=(1<<N)-1
    for V in cwr(range(n+1),N):
        size=1
        for d in V: size*=comb(n,d)
        if size>1300: continue
        s=0
        for ch in product(*[[sum(1<<x for x in c) for c in combinations([u for u in range(N) if u!=v],V[v])] for v in range(N)]):
            R={}
            f=lambda U:R.setdefault(U,None) or R.__setitem__(U,pairs(ch,U)) or R[U]
            for a,b in combinations(range(N),2): s+=f(full)-f(full^(1<<a))-f(full^(1<<b))+f(full^(1<<a)^(1<<b))
        assert Fr(s,size*comb(N,2))==(Dbar(list(V),n) if n>1 else 2*(Fr(sum(V),2)) ),(n,V)
        tot+=1
print('patterns compared, all equal:',tot,'%.1fs'%(time.time()-t0))
