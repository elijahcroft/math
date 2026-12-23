# Exhaustive TBR neighbourhood of T for every tree shape (or a slice), exact scores.
import sys,time
from pars import *
def tbr_neighbours(adj):
    edges=[(p,q) for p in adj for q in adj[p] if p<q]
    for (a,b) in edges:
        base=copy(adj)
        base[a].remove(b); base[b].remove(a)
        comps=[]
        ok=True
        for r in (a,b):
            # component of r
            seen={r}; st=[r]
            while st:
                v=st.pop()
                for w in base[v]:
                    if w not in seen: seen.add(w); st.append(w)
            comps.append(seen)
        # suppress a and b if internal
        for r in (a,b):
            if len(base[r])==2:
                x,y=base[r]
                base[x][base[x].index(r)]=y; base[y][base[y].index(r)]=x
                base[r]=[]
        def comp_edges(comp,r):
            nodes=[v for v in comp if v!=r or len(adj[r])==1]
            return [(p,q) for p in nodes for q in base[p] if p<q]
        EA=comp_edges(comps[0],a); EB=comp_edges(comps[1],b)
        leafA=len(adj[a])==1; leafB=len(adj[b])==1
        optsA=[None] if leafA else EA
        optsB=[None] if leafB else EB
        for ea in optsA:
            for eb in optsB:
                t=copy(base)
                if ea is not None:
                    p,q=ea; t[p][t[p].index(q)]=a; t[q][t[q].index(p)]=a; t[a]=[p,q]
                if eb is not None:
                    p,q=eb; t[p][t[p].index(q)]=b; t[q][t[q].index(p)]=b; t[b]=[p,q]
                t[a].append(b); t[b].append(a)
                yield t
if __name__=="__main__":
    n=int(sys.argv[1]); k=int(sys.argv[2]); lo=int(sys.argv[3]) if len(sys.argv)>3 else 0; hi=int(sys.argv[4]) if len(sys.argv)>4 else 10**9
    shapes=all_shapes(n); t0=time.time(); worst=None; tot=0
    for si,T in enumerate(shapes):
        if si<lo or si>=hi: continue
        cols,mask,m=alignment(T,n,k); base=score(T,cols,mask); assert base==k*m
        sT=splits(T,n); seen=set(); mn=None
        for U in tbr_neighbours(T):
            assert all(len(U[v]) in (1,3) for v in U) and len(U)==2*n-2
            s=splits(U,n)
            if s==sT or s in seen: continue
            seen.add(s); d=score(U,cols,mask)-base
            if mn is None or d<mn: mn=d
        nn=min(score(U,cols,mask)-base for U in nni_neighbours(T))
        tot+=len(seen)
        if worst is None or mn<worst[0]: worst=(mn,si,len(seen))
        if mn<=0: print("BAD",si,mn,flush=True)
        if mn!=nn: print("TBR min differs from NNI min",si,mn,nn,flush=True)
    print("n",n,"k",k,"shapes",len(shapes),"distinct TBR neighbours scored",tot,"min excess (half alignment)",worst,"sec",round(time.time()-t0),flush=True)
