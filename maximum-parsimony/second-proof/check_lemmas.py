# Independent checks of the pieces of the NNI theorem.
import random, itertools
from fractions import Fraction
from math import comb
from pars import *
from nni_scan import D as Dformula
rng=random.Random(1)
# (1) Steel's count by root set, brute force on random rooted trees.
def rooted_counts(n,rng):
    # random rooted binary tree on n leaves as nested structure; brute-force Fitch for all 2^n characters
    def rt(leaves):
        if len(leaves)==1: return leaves[0]
        rng.shuffle(leaves); c=rng.randint(1,len(leaves)-1)
        return (rt(leaves[:c]),rt(leaves[c:]))
    t=rt(list(range(n)))
    cnt={}
    for bits in range(1<<n):
        def f(x):
            if isinstance(x,int): return (1 if (bits>>x)&1 else 2),0
            (s1,c1),(s2,c2)=f(x[0]),f(x[1])
            return ((s1&s2),c1+c2) if s1&s2 else (3,c1+c2+1)
        s,c=f(t); cnt[(s,c)]=cnt.get((s,c),0)+1
    return cnt
for n in range(1,13):
    for rep in range(3):
        cnt=rooted_counts(n,rng)
        for k in range(0,n+1):
            ea=comb(n-k-1,k)*2**k if k<=n-1 else 0
            eab=(comb(n-k-1,k-1)*2**k if 1<=k<=n-1 else 0)
            assert cnt.get((1,k),0)==ea==cnt.get((2,k),0),(n,k)
            assert cnt.get((3,k),0)==eab,(n,k)
print("(1) Steel root-set counts verified, n<=12")
# (2) D formula vs brute force on NNI pairs of random trees
def sizes_around(adj,u,v,n):
    def sz(x,p):
        return 1 if len(adj[x])==1 else sum(sz(w,x) for w in adj[x] if w!=p)
    a,b=[w for w in adj[u] if w!=v]; c,d=[w for w in adj[v] if w!=u]
    return (sz(a,u),sz(b,u),sz(c,v),sz(d,v))
def G(ns,kmax):
    p=[1]
    for n in ns:
        q=[comb(n-j-1,j)*2**j if n-j-1>=0 else 0 for j in range(kmax+1)]
        r=[0]*(kmax+1)
        for i,a in enumerate(p):
            for j,b in enumerate(q):
                if i+j<=kmax: r[i+j]+=a*b
        p=r
    return p
tested=0
for n in range(4,15):
    for rep in range(6):
        T=random_tree(n,rng)
        sc=char_scores(T,n)
        for u in T:
            if len(T[u])!=3: continue
            for v in T[u]:
                if len(T[v])!=3 or v<u: continue
                ns=sizes_around(T,u,v,n)
                a,b=[w for w in T[u] if w!=v]; c,d=[w for w in T[v] if w!=u]
                for (s,t_) in ((b,c),(b,d)):
                    U=copy(T)
                    U[u][U[u].index(s)]=t_; U[v][U[v].index(t_)]=s
                    U[s][U[s].index(u)]=v; U[t_][U[t_].index(v)]=u
                    sc2=char_scores(U,n)
                    g=G(ns,n)
                    Dk,Ck=Dformula(ns,n//2+1)
                    for k in range(1,n//2+1):
                        sel=(sc==k)
                        brute=2*int((sc2[sel].astype(int)-k).sum())
                        closed=2*(g[k-1]-(g[k-2] if k>=2 else 0))
                        assert brute==closed==Dk[k],(n,ns,k,brute,closed,Dk[k])
                        tested+=1
print("(2) D_k = 2(g_{k-1}-g_{k-2}) verified against brute force,",tested,"cases")
# (3) Claim R for linear forests: m_j(H) * j*(L-j+1) >= m_{j-1}(H)*(L-2j+2)*(L-2j+1), L=N-c+1, 1<=j, 2j<=L+2
def M(path_sizes,deg):
    p=[1]
    for a in path_sizes:
        q=[comb(a-j,j) if a-j>=0 else 0 for j in range(deg+1)]
        r=[0]*(deg+1)
        for i,x in enumerate(p):
            for j,y in enumerate(q):
                if i+j<=deg: r[i+j]+=x*y
        p=r
    return p
cnt=0; eq=0
for c in range(1,6):
    for sizes in itertools.combinations_with_replacement(range(1,15 if c<=4 else 9),c):
        N=sum(sizes); L=N-c+1; m=M(sizes,N)
        for j in range(1,(L+2)//2+1):
            lhs=m[j]*j*(L-j+1); rhs=m[j-1]*(L-2*j+2)*(L-2*j+1)
            assert lhs>=rhs,(sizes,j)
            cnt+=1
        # identity check
        if c==2:
            a,b=sizes
            if a>=2 and b>=2:
                lhsP=M((a,b),N); r1=M((a+b-1,),N); r2=M((a-2,b-2),N)
                assert all(lhsP[i]==r1[i]+(r2[i-2] if i>=2 else 0) for i in range(N+1))
print("(3) Claim R verified on",cnt,"(forest,j) cases; product identity verified")
# (4) final theorem by direct scan: D_k>0 for all size quadruples with n>=3k+3, n<=70
bad=0
for n in range(4,71):
    for n1 in range(1,n//4+1):
        for n2 in range(n1,(n-n1)//3+1):
            for n3 in range(n2,(n-n1-n2)//2+1):
                n4=n-n1-n2-n3
                g=G((n1,n2,n3,n4),n//3+2)
                for k in range(1,n//3+2):
                    pos=g[k-1]>(g[k-2] if k>=2 else 0)
                    if n>=3*k+3: assert pos,(n,k)
print("(4) D_k>0 for every quadruple, n<=70, n>=3k+3")
# sharpness: (2,2,2,n-6)
for n in range(7,71):
    for k in range(2,n):
        g=G((2,2,2,n-6),n)
        if n<=3*k+2: assert g[k-1]<=g[k-2],(n,k)
print("(5) sharpness family (2,2,2,n-6): D_k<=0 whenever k>=2, n<=3k+2 (n<=70)")
