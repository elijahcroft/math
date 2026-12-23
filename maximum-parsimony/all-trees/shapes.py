# all unrooted binary tree shapes with n leaves: add a leaf to every edge, keep one of each shape
import json,sys
def canon(adj):
    def go(v,p): 
        k=sorted(go(w,v) for w in adj[v] if w!=p); return '('+''.join(k)+')'
    N=len(adj); best=None                                  # centroid-free: root at every edge would do; use all inner vertices and take the smallest
    return min(go(v,-1) for v in range(N) if len(adj[v])==3) if any(len(a)==3 for a in adj) else 'edge'
def add(adj,u,v):                                          # new inner vertex on edge uv with a new leaf
    a=[list(x) for x in adj]; w=len(a); l=w+1; a[u][a[u].index(v)]=w; a[v][a[v].index(u)]=w; a.append([u,v,l]); a.append([w]); return a
def relabel(adj):                                          # leaves 0..n-1, inner n..2n-3
    L=[v for v in range(len(adj)) if len(adj[v])==1]; I=[v for v in range(len(adj)) if len(adj[v])==3]; m={v:i for i,v in enumerate(L+I)}; out=[None]*len(adj)
    for v in range(len(adj)): out[m[v]]=[m[w] for w in adj[v]]
    return out
cur=[[[1],[0]]]; 
for n in range(3,int(sys.argv[1])+1):
    seen={}
    for a in cur:
        for u in range(len(a)):
            for v in a[u]:
                if u<v: b=add(a,u,v); seen.setdefault(canon(b),b)
    cur=list(seen.values()); print(n,len(cur))
    json.dump([relabel(a) for a in cur],open('shapes_%d.json'%n,'w'))
