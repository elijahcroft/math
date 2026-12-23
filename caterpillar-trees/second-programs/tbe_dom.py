# for all unrooted binary tree shapes with n leaves and each p: g_r(T) = # colourings with |S(E)-e/2|<=r for all clades
# question: is g_r(T) >= g_r(caterpillar) for every r (stochastic dominance)?  exact integers
import sys, functools
from math import comb
@functools.lru_cache(None)
def rooted(n):
    if n==1: return ['L']
    o=[]
    for i in range(1,n//2+1):
        A=rooted(i);B=rooted(n-i)
        if 2*i==n: o+=[(A[a],A[b]) for a in range(len(A)) for b in range(a,len(A))]
        else: o+=[(a,b) for a in A for b in B]
    return o
@functools.lru_cache(None)
def key(t):
    if t=='L': return 'L'
    a,b=sorted((key(t[0]),key(t[1])),key=lambda s:(len(s),s)); return '('+a+b+')'
def reroots(t):
    out=[key(t)]
    def rec(s,up):
        if s=='L': out.append(key(up)); return
        rec(s[0],(s[1],up)); rec(s[1],(s[0],up))
    rec(t,'L'); return out
def unrooted(n):
    d={}
    for t in rooted(n-1):
        k=min(reroots(t)); d.setdefault(k,t)
    return d
def conv(f,g,lo,hi):
    q={}
    for x,c in f.items():
        for y,k in g.items():
            if lo<=x+y<=hi: q[x+y]=q.get(x+y,0)+c*k
    return q
def count(t,e,lo,hi):   # t hangs from leaf 0
    leaf={s:1 for s in(-1,1) if lo<=s<=hi}
    def f(t): return leaf if t=='L' else conv(f(t[0]),f(t[1]),lo,hi)
    F=f(t); return sum(c*leaf.get(e-x,0) for x,c in F.items())
if __name__=='__main__':
    for n in range(6,int(sys.argv[1])+1):
        T=unrooted(n); cat='L'
        c='L'
        for _ in range(n-2): c=('L',c)
        for p in range(2,n//2+1):
            e=n-2*p; viol=0; mviol=0; ex=None
            Ks=[K for K in range(0,n+1) if e-K<=-1]
            gc=[count(c,e,e-K,K) for K in Ks]
            for k,t in T.items():
                g=[count(t,e,e-K,K) for K in Ks]
                if any(x<y for x,y in zip(g,gc)): viol+=1; ex=ex or (k,g,gc)
                if sum(g)<sum(gc): mviol+=1
            print('n',n,'p',p,'shapes',len(T),'dominance fails',viol,'mean fails',mviol,ex if viol and n<9 else '',flush=True)
