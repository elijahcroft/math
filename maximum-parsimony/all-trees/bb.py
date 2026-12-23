# Exhaustive branch and bound: all binary trees T' on n taxa with l(A_k(T),T') <= l(A_k(T),T).
# Lower bound for a partial tree on taxa order[0..i): score of the alignment restricted to those taxa (monotone under adding leaves).
import sys,time
from pars import *
def bb(n,cols,mask,bound,order_,limit_nodes=None):
    # start: 3 taxa star
    o=order_
    adj={o[0]:[n],o[1]:[n],o[2]:[n],n:[o[0],o[1],o[2]]}
    found=[]; stats=[0]
    def messages(adj):
        msg={}
        # iterative: postorder from root leaf o[0]
        root=o[0]; top=adj[root][0]
        stack=[(top,root,False)]; orderl=[]
        while stack:
            v,p,done=stack.pop()
            if done:
                c,d=[w for w in adj[v] if w!=p]
                A1,B1=msg[(c,v)];A2,B2=msg[(d,v)]
                ia=A1&A2; ib=B1&B2; e=mask&~(ia|ib)
                msg[(v,p)]=(ia|e,ib|e)
            elif len(adj[v])==1:
                msg[(v,p)]=(cols[v],cols[v]^mask)
            else:
                stack.append((v,p,True))
                for w in adj[v]:
                    if w!=p: stack.append((w,v,False))
                orderl.append((v,p))
        msg[(root,top)]=(cols[root],cols[root]^mask)
        # preorder: messages downward
        for v,p in orderl:
            c,d=[w for w in adj[v] if w!=p]
            for x,y in ((c,d),(d,c)):
                A1,B1=msg[(p,v)];A2,B2=msg[(y,v)]
                ia=A1&A2; ib=B1&B2; e=mask&~(ia|ib)
                msg[(v,x)]=(ia|e,ib|e)
        return msg
    def rec(adj,i,cur,nxt):
        stats[0]+=1
        if i==n:
            found.append((cur,splits_adj(adj,n,o[0]))); return
        x=o[i]; X=cols[x]; nX=X^mask
        msg=messages(adj)
        cand=[]
        for p in adj:
            for q in adj[p]:
                if p<q:
                    A1,B1=msg[(p,q)];A2,B2=msg[(q,p)]
                    ia=A1&A2; ib=B1&B2; e=mask&~(ia|ib)
                    RA=ia|e; RB=ib|e
                    d=((X&~RA)|(nX&~RB)).bit_count()
                    if cur+d<=bound: cand.append((cur+d,p,q))
        cand.sort()
        for s,p,q in cand:
            u=nxt
            adj[p][adj[p].index(q)]=u; adj[q][adj[q].index(p)]=u; adj[u]=[p,q,x]; adj[x]=[u]
            rec(adj,i+1,s,nxt+1)
            del adj[x]; del adj[u]
            adj[p][adj[p].index(u)]=q; adj[q][adj[q].index(u)]=p
    # score of initial star: characters where the 3 leaves are not all equal cost 1
    a,b,c=cols[o[0]],cols[o[1]],cols[o[2]]
    allA=a&b&c; allB=(a^mask)&(b^mask)&(c^mask)
    cur=(mask&~(allA|allB)).bit_count()
    rec(adj,3,cur,n+1)
    return found,stats[0]
def splits_adj(adj,n,root):
    S=set()
    def go(v,p):
        if len(adj[v])==1: return frozenset([v])
        L=frozenset()
        for w in adj[v]:
            if w!=p: L|=go(w,v)
        if 1<len(L)<n-1:
            S.add(L if root not in L else frozenset(range(n))-L)
        return L
    go(adj[root][0],root)
    return frozenset(S)
def far_order(T,n):
    # greedy farthest-point order by path distance in T
    import collections
    dist={}
    for s in range(n):
        d={s:0}; q=collections.deque([s])
        while q:
            v=q.popleft()
            for w in T[v]:
                if w not in d: d[w]=d[v]+1; q.append(w)
        dist[s]=d
    order_=[0]
    while len(order_)<n:
        best=max((x for x in range(n) if x not in order_),key=lambda x:(min(dist[x][y] for y in order_),-x))
        order_.append(best)
    return order_
if __name__=="__main__":
    n=int(sys.argv[1]); k=int(sys.argv[2])
    lo=int(sys.argv[3]) if len(sys.argv)>3 else 0; hi=int(sys.argv[4]) if len(sys.argv)>4 else 10**9
    mode=sys.argv[5] if len(sys.argv)>5 else "far"
    shapes=all_shapes(n)
    print("n",n,"k",k,"shapes",len(shapes),flush=True)
    for si,T in enumerate(shapes):
        if si<lo or si>=hi: continue
        t0=time.time()
        cols,mask,m=alignment(T,n,k)
        base=score(T,cols,mask); assert base==k*m
        o=far_order(T,n) if mode=="far" else list(range(n))
        found,nodes=bb(n,cols,mask,base,o)
        sT=splits(T,n)
        others=[(s,sp) for s,sp in found if sp!=sT]
        hasT=any(sp==sT for s,sp in found)
        print("shape",si,shape_canon(T),"m",m,"base",base,"nodes",nodes,"found",len(found),"T found",hasT,"others",len(others),"minother",min([s for s,_ in others],default=None),"sec",round(time.time()-t0,1),flush=True)
