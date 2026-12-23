# Exact tools: trees as adjacency dicts (leaves 0..n-1, inner n..2n-3); characters as bit columns in Python ints.
import sys, random, itertools
sys.setrecursionlimit(10000)

def tree_from_nested(t):
    """nested tuples with ints as leaves; top-level tuple of 3 (unrooted) or 2 (rooted -> edge)."""
    leaves=[]
    def collect(x):
        if isinstance(x,int): leaves.append(x)
        else:
            for y in x: collect(y)
    collect(t); n=len(leaves); assert sorted(leaves)==list(range(n))
    adj={i:[] for i in range(n)}; nxt=[n]
    def build(x):
        if isinstance(x,int): return x
        assert len(x)==2
        v=nxt[0]; nxt[0]+=1; adj[v]=[]
        for y in x:
            c=build(y); adj[v].append(c); adj[c].append(v)
        return v
    if len(t)==3:
        v=nxt[0]; nxt[0]+=1; adj[v]=[]
        for y in t:
            c=build(y); adj[v].append(c); adj[c].append(v)
    else:
        a=build(t[0]); b=build(t[1]); adj[a].append(b); adj[b].append(a)
    return adj

def order(adj):
    """postorder list of (node, child1, child2) rooted at leaf 0's neighbour, plus top node."""
    top=adj[0][0]; out=[]
    stack=[(top,0,False)]
    while stack:
        v,p,done=stack.pop()
        ch=[c for c in adj[v] if c!=p]
        if not ch: continue
        if done: out.append((v,ch[0],ch[1]))
        else:
            stack.append((v,p,True))
            for c in ch: stack.append((c,v,False))
    return out,top

def score(adj,cols,mask):
    """total parsimony score of the characters; cols[i] = int whose bit j is 1 iff char j has state a at leaf i."""
    post,top=order(adj)
    A={} ; B={}
    n=len(cols)
    for i in range(n):
        A[i]=cols[i]; B[i]=cols[i]^mask
    tot=0
    for v,c,d in post:
        ia=A[c]&A[d]; ib=B[c]&B[d]
        e=mask&~(ia|ib)
        tot+=e.bit_count()
        A[v]=ia|e; B[v]=ib|e   # if empty intersection, union = both (binary)
    ia=A[top]&A[0]; ib=B[top]&B[0]
    tot+=(mask&~(ia|ib)).bit_count()
    return tot

def char_scores(adj,n):
    """parsimony score of every character f with f(0)=a (bitmask c over leaves 1..n-1: bit i-1 =1 iff leaf i has state b). returns list len 2^(n-1)."""
    import numpy as np
    M=1<<(n-1)
    idx=np.arange(M,dtype=np.uint32)
    post,top=order(adj)
    A={};B={}
    A[0]=np.ones(M,dtype=bool);B[0]=np.zeros(M,dtype=bool)
    for i in range(1,n):
        b=((idx>>(i-1))&1).astype(bool); A[i]=~b; B[i]=b
    tot=np.zeros(M,dtype=np.int16)
    for v,c,d in post:
        ia=A[c]&A[d]; ib=B[c]&B[d]; e=~(ia|ib); tot+=e; A[v]=ia|e; B[v]=ib|e
    ia=A[top]&A[0]; ib=B[top]&B[0]; tot+=~(ia|ib)
    return tot

def alignment(adj,n,k):
    """columns for A_k(T) restricted to f(0)=a (the other half is the complement set, same scores on every tree)."""
    import numpy as np
    sc=char_scores(adj,n)
    chars=np.nonzero(sc==k)[0]
    m=len(chars)
    cols=[]
    for i in range(n):
        if i==0: cols.append((1<<m)-1)
        else:
            bits=((chars>>(i-1))&1)==0  # state a
            v=int.from_bytes(np.packbits(bits,bitorder='little').tobytes(),'little')
            cols.append(v)
    return cols,(1<<m)-1,m

def copy(adj): return {v:list(a) for v,a in adj.items()}

def spr_neighbours(adj):
    """yield all trees one SPR move away (with repeats)."""
    nodes=list(adj)
    for u in nodes:
        if len(adj[u])!=3: continue
        for v in adj[u]:
            # prune subtree containing v hanging from u; u is removed and re-inserted
            x,y=[w for w in adj[u] if w!=v]
            base=copy(adj)
            base[x][base[x].index(u)]=y; base[y][base[y].index(u)]=x
            # nodes on the v side
            side=set([u]); st=[v]
            while st:
                w=st.pop(); side.add(w)
                for z in base[w]:
                    if z not in side and z!=u: st.append(z)
            for p in base:
                if p in side: continue
                for q in base[p]:
                    if q in side or q<p: continue
                    if (p,q)==(min(x,y),max(x,y)): continue
                    t=copy(base)
                    t[p][t[p].index(q)]=u; t[q][t[q].index(p)]=u; t[u]=[v,p,q]
                    yield t

def nni_neighbours(adj):
    for u in adj:
        if len(adj[u])!=3: continue
        for v in adj[u]:
            if len(adj[v])!=3 or v<u: continue
            a,b=[w for w in adj[u] if w!=v]; c,d=[w for w in adj[v] if w!=u]
            for (s,t_) in ((b,c),(b,d)):
                t=copy(adj)
                t[u][t[u].index(s)]=t_; t[v][t[v].index(t_)]=s
                t[s][t[s].index(u)]=v; t[t_][t[t_].index(v)]=u
                yield t

def splits(adj,n):
    """set of nontrivial splits as frozenset of leaves not containing leaf 0."""
    post,top=order(adj); L={i:frozenset([i]) for i in range(n)}; S=set()
    for v,c,d in post:
        L[v]=L[c]|L[d]
        if 1<len(L[v])<n-1: S.add(L[v])
    return frozenset(S)

def random_tree(n,rng):
    adj={0:[1],1:[0]}; nxt=n
    # build by random insertion: start with edge 0-1
    for leaf in range(2,n):
        edges=[(p,q) for p in adj for q in adj[p] if p<q]
        p,q=rng.choice(edges)
        u=nxt; nxt+=1
        adj[p][adj[p].index(q)]=u; adj[q][adj[q].index(p)]=u; adj[u]=[p,q,leaf]; adj[leaf]=[u]
    return adj

def caterpillar(n):
    t=(0,1)
    for i in range(2,n-1): t=(t,i)
    return tree_from_nested((t[0],t[1],n-1)) if n==3 else tree_from_nested((t,n-1))

def shape_canon(adj):
    """canonical string of the unlabeled unrooted shape."""
    def enc(v,p):
        ch=[c for c in adj[v] if c!=p]
        if not ch: return "x"
        return "("+"".join(sorted(enc(c,v) for c in ch))+")"
    best=None
    for p in adj:
        for q in adj[p]:
            if p<q:
                a,b=sorted((enc(p,q),enc(q,p))); s=a+b
                if best is None or s<best: best=s
    return best

def all_shapes(n):
    """one labelled representative of every unrooted binary tree shape with n leaves."""
    cur={ "s":{0:[1000],1:[1000],2:[1000],1000:[0,1,2]} }
    for m in range(4,n+1):
        new={}
        for adj in cur.values():
            leaf=m-1; u=1000+m
            for p in list(adj):
                for q in adj[p]:
                    if p<q:
                        t=copy(adj); t[p][t[p].index(q)]=u; t[q][t[q].index(p)]=u; t[u]=[p,q,leaf]; t[leaf]=[u]
                        c=shape_canon(t)
                        if c not in new: new[c]=t
        cur=new
    out=[]
    for adj in cur.values():
        # relabel: leaves 0..n-1, inner n..
        leaves=sorted(v for v in adj if len(adj[v])==1); inner=sorted(v for v in adj if len(adj[v])==3)
        mp={v:i for i,v in enumerate(leaves)}; mp.update({v:n+i for i,v in enumerate(inner)})
        out.append({mp[v]:[mp[w] for w in adj[v]] for v in adj})
    return out
